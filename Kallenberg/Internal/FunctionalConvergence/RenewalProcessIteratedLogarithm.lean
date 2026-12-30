/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.SkorohodEmbeddingChecks
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkIteratedLogarithm
public import Mathlib.Probability.StrongLaw
public import Kallenberg.Internal.FunctionalConvergence.IteratedLogarithm
public import Kallenberg.Internal.FunctionalConvergence.RenewalCounting

/-! # Auxiliary results: law of the iterated logarithm for renewal processes

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.RenewalApproximation`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Deterministic renewal counting helpers -/

/-- A counting function for the sequence `n ↦ x0 + n` differs from `t` by a bounded error. -/
private lemma abs_count_sub_le_of_eq_add {x : ℕ → ℝ} {M : ℝ≥0 → ℕ} {x0 : ℝ}
    (hx : ∀ n : ℕ, x n = x0 + n)
    (hM : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ x n ≤ (t : ℝ)) :
    ∀ t : ℝ≥0, |(M t : ℝ) - (t : ℝ)| ≤ |x0| + 1 := by
  intro t
  have hupper : (M t : ℝ) - (t : ℝ) ≤ |x0| + 1 := by
    rcases Nat.eq_zero_or_pos (M t) with h0 | hpos
    · have ht : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
      rw [h0, Nat.cast_zero, zero_sub]
      linarith [abs_nonneg x0]
    · have hle : x (M t - 1) ≤ (t : ℝ) := (hM (M t - 1) t).1 (by omega)
      rw [hx (M t - 1), Nat.cast_sub hpos, Nat.cast_one] at hle
      have hle' : (M t : ℝ) - 1 + x0 ≤ (t : ℝ) := by linarith
      have hnegx0 : -x0 ≤ |x0| := by simpa using le_abs_self (-x0)
      linarith
  have hlower : (t : ℝ) - (M t : ℝ) ≤ |x0| + 1 := by
    by_cases ht : (t : ℝ) ≤ |x0|
    · have hMt : (0 : ℝ) ≤ (M t : ℝ) := Nat.cast_nonneg _
      linarith [le_abs_self |x0|]
    · push Not at ht
      let n : ℕ := ⌊(t : ℝ) - |x0|⌋₊
      have hn_nonneg : 0 ≤ (t : ℝ) - |x0| := by linarith
      have hn_le : (n : ℝ) ≤ (t : ℝ) - |x0| := Nat.floor_le hn_nonneg
      have hx_le_t : x n ≤ (t : ℝ) := by
        rw [hx n]
        have hx0 : x0 ≤ |x0| := le_abs_self x0
        linarith
      have hn_lt_M : n < M t := (hM n t).2 hx_le_t
      have hfloor_gt : (t : ℝ) - |x0| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      have hM_ge : (n : ℝ) + 1 ≤ (M t : ℝ) := by exact_mod_cast hn_lt_M
      linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Upper and lower bounds from the iterated-logarithm law for random walks -/

/-- If `a n / √(2 n log log n)` has upper limit `1`, and `w t / t → 1`, then the sequence
rescaled at the clock `w t` lies eventually below any level `c > σ`. -/
private lemma eventually_div_lil_le_of_limsup_seq
    {a : ℕ → ℝ} {w : ℝ≥0 → ℕ} {σ K c : ℝ}
    (hσ : 0 < σ) (hc : σ < c)
    (hlim : limsup (fun n : ℕ ↦ ((a n / lilNorm (n : ℝ) : ℝ) : EReal)) atTop = 1)
    (hw_top : Tendsto w atTop atTop)
    (hw_div : Tendsto (fun t : ℝ≥0 ↦ (w t : ℝ) / (t : ℝ)) atTop (𝓝 1)) :
    ∀ᶠ t : ℝ≥0 in atTop,
      (σ * a (w t) + K) / lilNorm (t : ℝ) ≤ c := by
  let r : ℝ := c / σ
  have hr : 1 < r := (one_lt_div hσ).2 hc
  let c1 : ℝ := (1 + r) / 2
  have hc1 : 1 < c1 := by dsimp [c1]; linarith
  have hc1r : c1 < r := by dsimp [c1]; linarith
  have hc1_pos : 0 < c1 := by linarith
  let q : ℝ := (1 + r / c1) / 2
  have hrc1 : 1 < r / c1 := (one_lt_div hc1_pos).2 hc1r
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hq : q < r / c1 := by dsimp [q]; linarith
  have hcq : c1 * q < r := by
    have h := mul_lt_mul_of_pos_right hq hc1_pos
    rwa [div_mul_cancel₀ _ hc1_pos.ne', mul_comm] at h
  have hmargin : 0 < c - σ * c1 * q := by
    have h := mul_lt_mul_of_pos_left hcq hσ
    have hsr : σ * r = c := by dsimp [r]; field_simp [hσ.ne']
    rw [hsr] at h
    nlinarith
  have hw_real_top : Tendsto (fun t : ℝ≥0 ↦ (w t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hw_top
  have hw_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < (w t : ℝ) :=
    hw_real_top.eventually (eventually_gt_atTop (0 : ℝ))
  have htnn_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < (t : ℝ) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually (eventually_gt_atTop (0 : ℝ))
  have hw_norm : Tendsto (fun t : ℝ≥0 ↦ lilNorm (w t : ℝ) / lilNorm (t : ℝ)) atTop (𝓝 1) :=
    tendsto_lilNorm_div_of_tendsto_div (hb := NNReal.tendsto_coe_atTop.2 tendsto_id)
      hw_div hw_pos htnn_pos
  have ha_ev : ∀ᶠ t : ℝ≥0 in atTop, a (w t) / lilNorm (w t : ℝ) ≤ c1 :=
    hw_top.eventually ((limsup_coe_eq_iff_forall_eventually_frequently.1 hlim).1 c1 hc1)
  have hnorm_le : ∀ᶠ t : ℝ≥0 in atTop, lilNorm (w t : ℝ) / lilNorm (t : ℝ) ≤ q :=
    (hw_norm.eventually (Iio_mem_nhds hq1)).mono fun t ht ↦ ht.le
  have hKsmall : ∀ᶠ t : ℝ≥0 in atTop, K / lilNorm (t : ℝ) < c - σ * c1 * q :=
    (tendsto_lilNorm_coe_atTop.const_div_atTop K).eventually (Iio_mem_nhds hmargin)
  have hNwt_pos : ∀ᶠ t : ℝ≥0 in atTop, 0 < lilNorm (w t : ℝ) :=
    hw_real_top.eventually eventually_lilNorm_pos
  filter_upwards [ha_ev, hnorm_le, hKsmall, eventually_lilNorm_coe_pos, hNwt_pos]
    with t ha hnorm hK htpos hwtpos
  have hratio_pos : 0 < lilNorm (w t : ℝ) / lilNorm (t : ℝ) := div_pos hwtpos htpos
  have hratio_nonneg : 0 ≤ lilNorm (w t : ℝ) / lilNorm (t : ℝ) := hratio_pos.le
  have ha_div : a (w t) / lilNorm (t : ℝ) ≤ c1 * q := by
    have hmul1 : (a (w t) / lilNorm (w t : ℝ)) *
        (lilNorm (w t : ℝ) / lilNorm (t : ℝ)) ≤
        c1 * (lilNorm (w t : ℝ) / lilNorm (t : ℝ)) :=
      mul_le_mul_of_nonneg_right ha hratio_nonneg
    have hmul2 : c1 * (lilNorm (w t : ℝ) / lilNorm (t : ℝ)) ≤ c1 * q :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have heq : a (w t) / lilNorm (t : ℝ) =
        (a (w t) / lilNorm (w t : ℝ)) * (lilNorm (w t : ℝ) / lilNorm (t : ℝ)) := by
      field_simp [hwtpos.ne', htpos.ne']
    rw [heq]
    exact hmul1.trans hmul2
  calc
    (σ * a (w t) + K) / lilNorm (t : ℝ)
        = σ * (a (w t) / lilNorm (t : ℝ)) + K / lilNorm (t : ℝ) := by
          rw [add_div, mul_div_assoc]
    _ ≤ σ * (c1 * q) + (c - σ * c1 * q) := by
          have hle := mul_le_mul_of_nonneg_left ha_div hσ.le
          linarith
    _ = c := by ring

/-- If `a n / √(2 n log log n)` has upper limit `1`, and `u n / n → 1` with `u n → ∞`, then for
every `c < σ` the rescaled sequence is frequently above `c`. -/
private lemma frequently_le_div_lil_of_limsup_seq
    {a : ℕ → ℝ} {u : ℕ → ℝ≥0} {σ K c : ℝ}
    (hσ : 0 < σ) (hc : c < σ)
    (hlim : limsup (fun n : ℕ ↦ ((a n / lilNorm (n : ℝ) : ℝ) : EReal)) atTop = 1)
    (hu_top : Tendsto u atTop atTop)
    (hu_div : Tendsto (fun n : ℕ ↦ (u n : ℝ) / (n : ℝ)) atTop (𝓝 1)) :
    ∃ᶠ n : ℕ in atTop, c ≤ (σ * a n + K) / lilNorm (u n : ℝ) := by
  have hu_real_top : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.2 hu_top
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < (u n : ℝ) :=
    hu_real_top.eventually (eventually_gt_atTop (0 : ℝ))
  have hn_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Nat.cast_pos.2 hn
  have hNn_pos : ∀ᶠ n : ℕ in atTop, 0 < lilNorm (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually eventually_lilNorm_pos
  have hNu_pos : ∀ᶠ n : ℕ in atTop, 0 < lilNorm (u n : ℝ) :=
    hu_real_top.eventually eventually_lilNorm_pos
  have hnorm : Tendsto (fun n : ℕ ↦ lilNorm (u n : ℝ) / lilNorm (n : ℝ)) atTop (𝓝 1) :=
    tendsto_lilNorm_div_of_tendsto_div (hb := tendsto_natCast_atTop_atTop)
      hu_div hu_pos hn_pos
  have hKterm : Tendsto (fun n : ℕ ↦ K / lilNorm (u n : ℝ)) atTop (𝓝 0) :=
    (tendsto_lilNorm_atTop.comp hu_real_top).const_div_atTop K
  rcases lt_or_ge c 0 with hcneg | hcnonneg
  · have hfreq : ∃ᶠ n : ℕ in atTop, (0 : ℝ) ≤ a n / lilNorm (n : ℝ) :=
      (limsup_coe_eq_iff_forall_eventually_frequently.1 hlim).2 0 zero_lt_one
    have hKsmall : ∀ᶠ n : ℕ in atTop, c / 2 < K / lilNorm (u n : ℝ) :=
      hKterm.eventually (Ioi_mem_nhds (show c / 2 < 0 by linarith))
    refine (hfreq.and_eventually (hn_pos.and (hNn_pos.and (hNu_pos.and hKsmall)))).mono ?_
    rintro n ⟨hfa, hnp, hNnp, hNup, hKn⟩
    have hratio_pos : 0 < lilNorm (n : ℝ) / lilNorm (u n : ℝ) := div_pos hNnp hNup
    have han : 0 ≤ a n := by
      have h := hfa
      have heq : a n = (a n / lilNorm (n : ℝ)) * lilNorm (n : ℝ) := by
        field_simp [hNnp.ne']
      rw [heq]
      exact mul_nonneg h hNnp.le
    have hdiv_nonneg : 0 ≤ a n / lilNorm (u n : ℝ) := div_nonneg han hNup.le
    have hrew : (σ * a n + K) / lilNorm (u n : ℝ) =
        σ * (a n / lilNorm (u n : ℝ)) + K / lilNorm (u n : ℝ) := by
      rw [add_div, mul_div_assoc]
    rw [hrew]
    have h1 : 0 ≤ σ * (a n / lilNorm (u n : ℝ)) := mul_nonneg hσ.le hdiv_nonneg
    linarith
  · let r : ℝ := c / σ
    have hr : 0 ≤ r := div_nonneg hcnonneg hσ.le
    have hr1 : r < 1 := (div_lt_one hσ).2 hc
    let c0 : ℝ := (1 + r) / 2
    have hc0_lt1 : c0 < 1 := by dsimp [c0]; linarith
    have hrc0 : r < c0 := by dsimp [c0]; linarith
    have hc0_pos : 0 < c0 := by linarith
    let r1 : ℝ := (r + c0) / 2
    have hrr1 : r < r1 := by dsimp [r1]; linarith
    have hr1c0 : r1 < c0 := by dsimp [r1]; linarith
    have hr1_pos : 0 < r1 := by linarith
    have hfreq : ∃ᶠ n : ℕ in atTop, c0 ≤ a n / lilNorm (n : ℝ) :=
      (limsup_coe_eq_iff_forall_eventually_frequently.1 hlim).2 c0 hc0_lt1
    have hc0r1_gt1 : 1 < c0 / r1 := (one_lt_div hr1_pos).2 hr1c0
    have hnorm_lt : ∀ᶠ n : ℕ in atTop, lilNorm (u n : ℝ) / lilNorm (n : ℝ) < c0 / r1 :=
      hnorm.eventually (Iio_mem_nhds hc0r1_gt1)
    have hσr1_gt_c : c < σ * r1 := by
      have h := mul_lt_mul_of_pos_left hrr1 hσ
      have hsr : σ * r = c := by dsimp [r]; field_simp [hσ.ne']
      linarith
    have hmargin : 0 < σ * r1 - c := sub_pos.2 hσr1_gt_c
    have hKsmall : ∀ᶠ n : ℕ in atTop, -(σ * r1 - c) / 2 < K / lilNorm (u n : ℝ) :=
      hKterm.eventually (Ioi_mem_nhds (show -(σ * r1 - c) / 2 < 0 by linarith))
    refine (hfreq.and_eventually
      (hnorm_lt.and (hNn_pos.and (hNu_pos.and hKsmall)))).mono ?_
    rintro n ⟨hfa, hnlt, hNnp, hNup, hKn⟩
    have hnorm_pos : 0 < lilNorm (u n : ℝ) / lilNorm (n : ℝ) := div_pos hNup hNnp
    have hfac : r1 < c0 * (lilNorm (n : ℝ) / lilNorm (u n : ℝ)) := by
      have hinv : r1 < c0 / (lilNorm (u n : ℝ) / lilNorm (n : ℝ)) := by
        rw [lt_div_iff₀ hnorm_pos]
        simpa [mul_comm] using (lt_div_iff₀ hr1_pos).1 hnlt
      have hkeq : c0 / (lilNorm (u n : ℝ) / lilNorm (n : ℝ)) =
          c0 * (lilNorm (n : ℝ) / lilNorm (u n : ℝ)) := by
        field_simp [hNnp.ne', hNup.ne']
      rwa [← hkeq]
    have ha_div : r1 < a n / lilNorm (u n : ℝ) := by
      have h1 : c0 ≤ a n / lilNorm (n : ℝ) := hfa
      have h2 : c0 * (lilNorm (n : ℝ) / lilNorm (u n : ℝ)) ≤
          (a n / lilNorm (n : ℝ)) * (lilNorm (n : ℝ) / lilNorm (u n : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (div_pos hNnp hNup).le
      have heq : (a n / lilNorm (n : ℝ)) * (lilNorm (n : ℝ) / lilNorm (u n : ℝ)) =
          a n / lilNorm (u n : ℝ) := by
        field_simp [hNnp.ne', hNup.ne']
      rw [heq] at h2
      exact hfac.trans_le h2
    have hrew : (σ * a n + K) / lilNorm (u n : ℝ) =
        σ * (a n / lilNorm (u n : ℝ)) + K / lilNorm (u n : ℝ) := by
      rw [add_div, mul_div_assoc]
    rw [hrew]
    have hmul : σ * r1 < σ * (a n / lilNorm (u n : ℝ)) :=
      mul_lt_mul_of_pos_left ha_div hσ
    linarith

/-! ### Pathwise almost-sure limits for the counting process -/

/-- If the path is `n ↦ x0 + n`, both normalized limits of the counting process vanish. -/
private lemma limsup_count_sub_lil_eq_zero_of_add {x : ℕ → ℝ} {M : ℝ≥0 → ℕ} {x0 : ℝ}
    (hx : ∀ n : ℕ, x n = x0 + n)
    (hM : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ x n ≤ (t : ℝ)) :
    limsup (fun t : ℝ≥0 ↦ ((((M t : ℝ) - (t : ℝ)) / lilNorm (t : ℝ) : ℝ) : EReal)) atTop = 0 ∧
    limsup (fun t : ℝ≥0 ↦ ((((t : ℝ) - (M t : ℝ)) / lilNorm (t : ℝ) : ℝ) : EReal)) atTop = 0 := by
  have hbound := abs_count_sub_le_of_eq_add hx hM
  have hdivtop : Tendsto (fun t : ℝ≥0 ↦ (|x0| + 1) / lilNorm (t : ℝ)) atTop (𝓝 0) :=
    tendsto_lilNorm_coe_atTop.const_div_atTop (|x0| + 1)
  have hu1 : Tendsto (fun t : ℝ≥0 ↦ ((M t : ℝ) - (t : ℝ)) / lilNorm (t : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdivtop
    filter_upwards [eventually_lilNorm_coe_pos] with t hpos
    have hsym : ‖((M t : ℝ) - (t : ℝ)) / lilNorm (t : ℝ)‖ =
        |(M t : ℝ) - (t : ℝ)| / lilNorm (t : ℝ) := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    rw [hsym]
    exact div_le_div_of_nonneg_right (hbound t) hpos.le
  have hu2 : Tendsto (fun t : ℝ≥0 ↦ ((t : ℝ) - (M t : ℝ)) / lilNorm (t : ℝ)) atTop (𝓝 0) := by
    have hneg := hu1.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun t ↦ ?_
    ring
  exact ⟨(EReal.tendsto_coe.2 hu1).limsup_eq, (EReal.tendsto_coe.2 hu2).limsup_eq⟩

/-- Pathwise form of the law of the iterated logarithm for renewal counting processes when
`σ > 0`: if `σ S n = n - (x n - x0)` and the normalized upper limits of `S` and `-S` are both
`1`, then the normalized upper limits of the centered counting process and of its negative are
both `σ`. -/
private lemma limsup_count_sub_lil_eq_of_limsup_sum_range
    {x S : ℕ → ℝ} {M : ℝ≥0 → ℕ} {σ x0 : ℝ}
    (hσ : 0 < σ)
    (hxnonneg : ∀ n : ℕ, 0 ≤ x n)
    (hiff : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ x n ≤ (t : ℝ))
    (hSrel : ∀ n : ℕ, σ * S n = (n : ℝ) - (x n - x0))
    (hS1 : limsup (fun n : ℕ ↦ ((S n / lilNorm (n : ℝ) : ℝ) : EReal)) atTop = 1)
    (hS2 : limsup (fun n : ℕ ↦ ((-S n / lilNorm (n : ℝ) : ℝ) : EReal)) atTop = 1)
    (hxdiv : Tendsto (fun n : ℕ ↦ x n / (n : ℝ)) atTop (𝓝 1)) :
    limsup (fun t : ℝ≥0 ↦ ((((M t : ℝ) - (t : ℝ)) / lilNorm (t : ℝ) : ℝ) : EReal)) atTop = σ ∧
    limsup (fun t : ℝ≥0 ↦ ((((t : ℝ) - (M t : ℝ)) / lilNorm (t : ℝ) : ℝ) : EReal)) atTop = σ := by
  have hMtop : Tendsto M atTop atTop := tendsto_atTop_of_forall_lt_iff_le hiff
  have hMsubtop : Tendsto (fun t : ℝ≥0 ↦ M t - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hMtop
  have hMdiv : Tendsto (fun t : ℝ≥0 ↦ (M t : ℝ) / (t : ℝ)) atTop (𝓝 1) :=
    tendsto_natCast_div_of_forall_lt_iff_le hiff hxdiv
  have hMsubdiv : Tendsto (fun t : ℝ≥0 ↦ ((M t - 1 : ℕ) : ℝ) / (t : ℝ)) atTop (𝓝 1) :=
    tendsto_natCast_sub_one_div hMdiv
  have hx_top : Tendsto x atTop atTop :=
    Filter.Tendsto.num tendsto_natCast_atTop_atTop one_pos hxdiv
  let u0 : ℕ → ℝ≥0 := fun n ↦ (x n).toNNReal
  have hu0_real : Tendsto (fun n : ℕ ↦ (u0 n : ℝ)) atTop atTop := by
    refine hx_top.congr' ?_
    filter_upwards [] with n
    exact (Real.coe_toNNReal (x n) (hxnonneg n)).symm
  have hu0_top : Tendsto u0 atTop atTop := NNReal.tendsto_coe_atTop.1 hu0_real
  have hu0_div : Tendsto (fun n : ℕ ↦ (u0 n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine hxdiv.congr' ?_
    filter_upwards [] with n
    rw [Real.coe_toNNReal (x n) (hxnonneg n)]
  let v0 : ℕ → ℝ≥0 := fun n ↦ (x n - 1).toNNReal
  have hv0_eq : ∀ᶠ n : ℕ in atTop, (v0 n : ℝ) = x n - 1 := by
    filter_upwards [hx_top.eventually_gt_atTop (1 : ℝ)] with n hn
    exact Real.coe_toNNReal _ (by linarith)
  have hv0_real : Tendsto (fun n : ℕ ↦ (v0 n : ℝ)) atTop atTop := by
    have hsub : Tendsto (fun n : ℕ ↦ x n - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hx_top
    refine hsub.congr' ?_
    filter_upwards [hv0_eq] with n hn
    exact hn.symm
  have hv0_top : Tendsto v0 atTop atTop := NNReal.tendsto_coe_atTop.1 hv0_real
  have hv0_div : Tendsto (fun n : ℕ ↦ (v0 n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (x n - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h := hxdiv.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [] with n
      rw [sub_div]
    refine hsub.congr' ?_
    filter_upwards [hv0_eq] with n hn
    rw [← hn]
  have hE1_upper : ∀ c : ℝ, σ < c →
      ∀ᶠ t : ℝ≥0 in atTop,
        ((M t : ℝ) - (t : ℝ)) / lilNorm (t : ℝ) ≤ c := by
    intro c hc
    have hmain := eventually_div_lil_le_of_limsup_seq
      (a := S) (w := fun t ↦ M t - 1) (σ := σ) (K := 1 - x0) (c := c)
      hσ hc hS1 hMsubtop hMsubdiv
    filter_upwards [hmain, hMtop.eventually_gt_atTop (1 : ℕ),
      eventually_lilNorm_coe_pos] with t ht hm hpos
    have hMge1 : 1 ≤ M t := le_of_lt hm
    have hsub_lt : M t - 1 < M t := by omega
    have hXle : x (M t - 1) ≤ (t : ℝ) := (hiff (M t - 1) t).1 hsub_lt
    have hSrel' := hSrel (M t - 1)
    have hnat : ((M t - 1 : ℕ) : ℝ) = (M t : ℝ) - 1 := by
      rw [Nat.cast_sub hMge1, Nat.cast_one]
    have hxeq : x (M t - 1) = x0 + ((M t - 1 : ℕ) : ℝ) - σ * S (M t - 1) := by
      linarith
    have hbound : (M t : ℝ) - (t : ℝ) ≤ σ * S (M t - 1) + (1 - x0) := by
      have h1 : (M t : ℝ) - (t : ℝ) ≤ (M t : ℝ) - x (M t - 1) := by linarith
      calc
        (M t : ℝ) - (t : ℝ) ≤ (M t : ℝ) - x (M t - 1) := h1
        _ = σ * S (M t - 1) + (1 - x0) := by rw [hxeq, hnat]; ring
    rw [div_le_iff₀ hpos]
    have ht' := (div_le_iff₀ hpos).1 ht
    linarith
  have hE2_upper : ∀ c : ℝ, σ < c →
      ∀ᶠ t : ℝ≥0 in atTop,
        ((t : ℝ) - (M t : ℝ)) / lilNorm (t : ℝ) ≤ c := by
    intro c hc
    have hmain := eventually_div_lil_le_of_limsup_seq
      (a := fun n ↦ -S n) (w := M) (σ := σ) (K := x0) (c := c)
      hσ hc hS2 hMtop hMdiv
    filter_upwards [hmain, eventually_lilNorm_coe_pos] with t ht hpos
    have hXt : (t : ℝ) < x (M t) := by
      by_contra hle
      have hxle : x (M t) ≤ (t : ℝ) := le_of_not_gt hle
      exact lt_irrefl (M t) ((hiff (M t) t).2 hxle)
    have hSrel' := hSrel (M t)
    have hxM : x (M t) = x0 + (M t : ℝ) - σ * S (M t) := by linarith
    have hbound : (t : ℝ) - (M t : ℝ) ≤ σ * (-S (M t)) + x0 := by
      have h1 : (t : ℝ) - (M t : ℝ) ≤ x (M t) - (M t : ℝ) := by linarith
      calc
        (t : ℝ) - (M t : ℝ) ≤ x (M t) - (M t : ℝ) := h1
        _ = σ * (-S (M t)) + x0 := by rw [hxM]; ring
    rw [div_le_iff₀ hpos]
    have ht' := (div_le_iff₀ hpos).1 ht
    linarith
  have hE1_lower : ∀ c : ℝ, c < σ →
      ∃ᶠ t : ℝ≥0 in atTop,
        c ≤ ((M t : ℝ) - (t : ℝ)) / lilNorm (t : ℝ) := by
    intro c hc
    have hmain := frequently_le_div_lil_of_limsup_seq
      (a := S) (u := u0) (σ := σ) (K := 1 - x0) (c := c)
      hσ hc hS1 hu0_top hu0_div
    have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < lilNorm (u0 n : ℝ) :=
      hu0_real.eventually eventually_lilNorm_pos
    have hfreq_target : ∃ᶠ n : ℕ in atTop,
        c ≤ ((M (u0 n) : ℝ) - ((u0 n : ℝ))) / lilNorm (u0 n : ℝ) := by
      refine (hmain.and_eventually hpos_ev).mono ?_
      rintro n ⟨hfn, hpos⟩
      have ht_eq : (u0 n : ℝ) = x n := Real.coe_toNNReal (x n) (hxnonneg n)
      have hn_lt : n < M (u0 n) := by
        refine (hiff n (u0 n)).2 ?_
        rw [ht_eq]
      have hMge_nat : n + 1 ≤ M (u0 n) := Nat.succ_le_of_lt hn_lt
      have hMge : (n : ℝ) + 1 ≤ (M (u0 n) : ℝ) := by exact_mod_cast hMge_nat
      have hSrel' := hSrel n
      have hbound : σ * S n + (1 - x0) ≤ (M (u0 n) : ℝ) - ((u0 n : ℝ)) := by
        rw [ht_eq]
        linarith
      exact hfn.trans (div_le_div_of_nonneg_right hbound hpos.le)
    exact hu0_top.frequently hfreq_target
  have hE2_lower : ∀ c : ℝ, c < σ →
      ∃ᶠ t : ℝ≥0 in atTop,
        c ≤ ((t : ℝ) - (M t : ℝ)) / lilNorm (t : ℝ) := by
    intro c hc
    have hmain := frequently_le_div_lil_of_limsup_seq
      (a := fun n ↦ -S n) (u := v0) (σ := σ) (K := x0 - 1) (c := c)
      hσ hc hS2 hv0_top hv0_div
    have hv_ev : ∀ᶠ n : ℕ in atTop,
        0 < lilNorm (v0 n : ℝ) ∧ (v0 n : ℝ) = x n - 1 := by
      filter_upwards [hv0_real.eventually eventually_lilNorm_pos, hv0_eq] with n hpos heq
      exact ⟨hpos, heq⟩
    have hfreq_target : ∃ᶠ n : ℕ in atTop,
        c ≤ (((v0 n : ℝ)) - (M (v0 n) : ℝ)) / lilNorm (v0 n : ℝ) := by
      refine (hmain.and_eventually hv_ev).mono ?_
      rintro n ⟨hfn, hpos, ht_eq⟩
      have hMle : M (v0 n) ≤ n := by
        by_contra hgt
        have hlt : n < M (v0 n) := Nat.lt_of_not_ge hgt
        have hxle : x n ≤ ((v0 n : ℝ)) := (hiff n (v0 n)).1 hlt
        linarith
      have hSrel' := hSrel n
      have hbound : σ * (-S n) + (x0 - 1) ≤ ((v0 n : ℝ)) - (M (v0 n) : ℝ) := by
        have hMle' : (M (v0 n) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMle
        linarith
      exact hfn.trans (div_le_div_of_nonneg_right hbound hpos.le)
    exact hv0_top.frequently hfreq_target
  constructor
  · refine limsup_coe_eq_iff_forall_eventually_frequently.2 ⟨hE1_upper, hE1_lower⟩
  · refine limsup_coe_eq_iff_forall_eventually_frequently.2 ⟨hE2_upper, hE2_lower⟩

/-! ### Standardizing a step with mean `1` and variance `σ ^ 2` -/

/-- For a variable with law `μ` of mean `1` and variance `σ ^ 2`, `(1 - X) / σ` has mean `0` and
second moment `1`. -/
private lemma mean_sq_transformed_of_hasLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ0 : Ω → ℝ} {μ : Measure ℝ} {σ : ℝ} [IsProbabilityMeasure μ]
    (hξ : HasLaw ξ0 μ P) (hμ2 : MemLp (fun x : ℝ ↦ x) 2 μ)
    (hmean : ∫ x, x ∂μ = 1) (hvar : Var[fun x : ℝ ↦ x; μ] = σ ^ 2) (hσ : σ ≠ 0) :
    ∫ ω, (1 - ξ0 ω) / σ ∂P = 0 ∧
      ∫ ω, ((1 - ξ0 ω) / σ) ^ 2 ∂P = 1 := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := MemLp.integrable (by norm_num) hμ2
  constructor
  · have hcomp : ∫ ω, (1 - ξ0 ω) / σ ∂P = ∫ x : ℝ, (1 - x) / σ ∂μ :=
      hξ.integral_comp (f := fun x : ℝ ↦ (1 - x) / σ) (by fun_prop)
    rw [hcomp]
    have hsubint : Integrable (fun x : ℝ ↦ 1 - x) μ :=
      (integrable_const (1 : ℝ)).sub hint_id
    have hlin : ∫ x : ℝ, (1 - x) / σ ∂μ = (∫ x : ℝ, (1 - x) ∂μ) / σ :=
      integral_div σ (fun x : ℝ ↦ 1 - x)
    have hsub : ∫ x : ℝ, (1 - x) ∂μ = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)) hint_id, integral_const]
      simp [hmean]
    rw [hlin, hsub, zero_div]
  · have hcomp : ∫ ω, ((1 - ξ0 ω) / σ) ^ 2 ∂P =
        ∫ x : ℝ, ((1 - x) / σ) ^ 2 ∂μ :=
      hξ.integral_comp (f := fun x : ℝ ↦ ((1 - x) / σ) ^ 2) (by fun_prop)
    rw [hcomp]
    have hvint : ∫ x : ℝ, (x - 1) ^ 2 ∂μ = σ ^ 2 := by
      have h := variance_eq_integral (μ := μ) (X := fun x : ℝ ↦ x) measurable_id.aemeasurable
      rw [hvar] at h
      have hμid : μ[fun x : ℝ ↦ x] = 1 := hmean
      rw [hμid] at h
      exact h.symm
    have hfun : (fun x : ℝ ↦ ((1 - x) / σ) ^ 2) =
        fun x : ℝ ↦ (x - 1) ^ 2 / σ ^ 2 := by
      funext x
      field_simp [hσ]
      ring
    rw [hfun, integral_div (σ ^ 2) (fun x : ℝ ↦ (x - 1) ^ 2), hvint,
      div_self (pow_ne_zero 2 hσ)]

/-- [kallenberg2021], Corollary 22.14 (i): let `N` be a renewal process based on a law `μ` on
`[0, ∞)` with mean `1` and finite variance `σ²`, `σ ≥ 0`, with any law `ν` on `[0, ∞)` for the first
renewal time. Then almost surely the upper limits of `(N_t - t) / √(2 t log log t)` and of
`-(N_t - t) / √(2 t log log t)`, as `t → ∞`, are both equal to `σ`. The variance `0` is allowed. -/
theorem ae_limsup_renewalCountingProcess_sub_div_sqrt_mul_log_log_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (hμ2 : MemLp (fun x ↦ x) 2 μ) (hmean : ∫ x, x ∂μ = 1) {σ : ℝ} (hσ : 0 ≤ σ) (hvar : Var[fun x ↦ x; μ] = σ ^ 2) :
    ∀ᵐ ω ∂P,
      limsup (fun t : ℝ≥0 ↦
        (((renewalCountingProcess X t ω - t) / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal)) atTop = σ ∧
      limsup (fun t : ℝ≥0 ↦
        ((-(renewalCountingProcess X t ω - t) / √(2 * t * Real.log (Real.log t)) : ℝ) : EReal)) atTop = σ := by
  have hPprob : IsProbabilityMeasure P := hX.isRandomWalk_sub.iIndepFun_step.isProbabilityMeasure
  obtain ⟨hX0law, ξ, hξi, hξlaw, -, hsumX⟩ :=
    (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum (X := X) (P := P) (μ := μ) (ν := ν)).1 hX
  have hμprob : IsProbabilityMeasure μ := (hξlaw 0).isProbabilityMeasure_iff.1 hPprob
  have hμ0 : μ {0} < 1 := measure_singleton_zero_lt_one_of_integral_eq_one hmean
  have hX0nonneg_ae : ∀ᵐ ω ∂P, 0 ≤ X 0 ω := by
    rw [ae_iff]
    have h := hX0law.measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio
    simpa only [not_le] using h.trans hν
  have hξnonneg_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, 0 ≤ ξ k ω := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    have h := (hξlaw k).measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio
    simpa only [not_le] using h.trans hμ
  have hintμ : Integrable (fun x : ℝ ↦ x) μ := MemLp.integrable (by norm_num) hμ2
  have hξ0mean : ∫ ω, ξ 0 ω ∂P = 1 := by
    have h := (hξlaw 0).integral_comp (f := fun x : ℝ ↦ x) (by fun_prop)
    simpa [Function.comp_def, hmean] using h
  have hSLLN : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, ξ k ω) / (n : ℝ)) atTop (𝓝 1) := by
    have hint : Integrable (ξ 0) P := (hξlaw 0).integrable hintμ
    have hlaw := strong_law_ae_real ξ hint (fun i j hij ↦ hξi.indepFun hij) fun n ↦
      (hξlaw n).identDistrib (hξlaw 0)
    rwa [hξ0mean] at hlaw
  rcases lt_or_eq_of_le hσ with hσpos | hσeq
  · let f : ℝ → ℝ := fun x ↦ (1 - x) / σ
    have hfm : Measurable f := by fun_prop
    let η : ℕ → Ω → ℝ := fun k ω ↦ f (ξ k ω)
    have hηi : iIndepFun η P := by
      simpa [η, Function.comp_def] using hξi.comp (fun _ ↦ f) (fun _ ↦ hfm)
    have hηid : ∀ k, IdentDistrib (η k) (η 0) P P := by
      intro k
      have h := ((hξlaw k).identDistrib (hξlaw 0)).comp hfm
      simpa [η, Function.comp_def] using h
    have hmeanvar := mean_sq_transformed_of_hasLaw (ξ0 := ξ 0) (hξ := hξlaw 0)
      hμ2 hmean hvar hσpos.ne'
    have hmeanη : ∫ ω, η 0 ω ∂P = 0 := by simpa [η, f] using hmeanvar.1
    have hvarη : ∫ ω, η 0 ω ^ 2 ∂P = 1 := by simpa [η, f] using hmeanvar.2
    let ηneg : ℕ → Ω → ℝ := fun k ω ↦ -η k ω
    let neg : ℝ → ℝ := fun x ↦ -x
    have hnegm : Measurable neg := by fun_prop
    have hηnegi : iIndepFun ηneg P := by
      simpa [ηneg, neg, Function.comp_def] using
        hηi.comp (fun _ ↦ neg) (fun _ ↦ hnegm)
    have hηnegid : ∀ k, IdentDistrib (ηneg k) (ηneg 0) P P := by
      intro k
      have h := (hηid k).comp hnegm
      simpa [ηneg, neg, Function.comp_def] using h
    have hmeanneg : ∫ ω, ηneg 0 ω ∂P = 0 := by
      simp only [ηneg]
      rw [integral_neg, hmeanη, neg_zero]
    have hvarneg : ∫ ω, ηneg 0 ω ^ 2 ∂P = 1 := by
      have hfun : (fun ω ↦ ηneg 0 ω ^ 2) = fun ω ↦ η 0 ω ^ 2 := by
        funext ω
        simp [ηneg]
      rw [hfun, hvarη]
    have hLIL1 := ae_limsup_sum_range_div_sqrt_mul_log_log_eq_one hηi hηid hmeanη hvarη
    have hLIL2 := ae_limsup_sum_range_div_sqrt_mul_log_log_eq_one hηnegi hηnegid hmeanneg hvarneg
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, η k ω
    filter_upwards [hX0nonneg_ae, hξnonneg_ae, hsumX,
      ae_lt_renewalCountingProcess_iff hX hμ hμ0,
      hSLLN, hLIL1, hLIL2] with ω hX0nn hξnn hsum hcount hSLLNh hLIL1h hLIL2h
    have hS1 : limsup (fun n : ℕ ↦ ((S n ω / lilNorm (n : ℝ) : ℝ) : EReal)) atTop = 1 := by
      simpa [S, η, f, lilNorm] using hLIL1h
    have hS2 : limsup (fun n : ℕ ↦ ((-S n ω / lilNorm (n : ℝ) : ℝ) : EReal)) atTop = 1 := by
      simpa [ηneg, S, lilNorm, Finset.sum_neg_distrib] using hLIL2h
    have hXnonneg : ∀ n : ℕ, 0 ≤ X n ω := by
      intro n
      rw [hsum n]
      exact add_nonneg hX0nn (Finset.sum_nonneg fun k _ ↦ hξnn k)
    have hxdiv : Tendsto (fun n : ℕ ↦ X n ω / (n : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (X 0 ω)).add hSLLNh
      rw [zero_add] at h
      refine h.congr' ?_
      filter_upwards [] with n
      rw [hsum n, add_div]
    choose M hM using fun t : ℝ≥0 ↦ exists_nat_renewalCountingProcess_eq X t ω
    have hiff : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ X n ω ≤ (t : ℝ) := by
      intro n t
      rw [← hcount n t, hM t, Nat.cast_lt]
    have hSrel : ∀ n : ℕ, σ * S n ω = (n : ℝ) - (X n ω - X 0 ω) := by
      intro n
      have hSdef : S n ω = ((n : ℝ) - ∑ k ∈ Finset.range n, ξ k ω) / σ := by
        simp only [S, η, f]
        rw [← Finset.sum_div]
        congr 1
        rw [Finset.sum_sub_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hSdef, hsum n]
      field_simp [hσpos.ne']
      ring
    have hres := limsup_count_sub_lil_eq_of_limsup_sum_range
      (x := fun n ↦ X n ω) (S := fun n ↦ S n ω) (M := M) (σ := σ) (x0 := X 0 ω)
      hσpos hXnonneg hiff hSrel hS1 hS2 hxdiv
    constructor
    · simpa only [hM, lilNorm] using hres.1
    · simpa only [hM, neg_sub, lilNorm] using hres.2
  · have hσ0 : σ = 0 := hσeq.symm
    subst σ
    have hv0 : Var[fun x : ℝ ↦ x; μ] = 0 := by
      rw [hvar]
      norm_num
    have hμid : ∀ᵐ x ∂μ, x = 1 := by
      have h := ae_eq_integral_of_variance_eq_zero hμ2 hv0
      rwa [hmean] at h
    have hξone : ∀ k : ℕ, ∀ᵐ ω ∂P, ξ k ω = 1 := by
      intro k
      exact ((hξlaw k).ae_iff (p := fun x : ℝ ↦ x = 1)
        (measurableSet_setOfPred.mp (measurableSet_singleton 1))).2 hμid
    have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ξ k ω = 1 := by
      rw [ae_all_iff]
      exact hξone
    filter_upwards [hsumX, hall, ae_lt_renewalCountingProcess_iff hX hμ hμ0] with ω hsum hξ1 hcount
    have hxadd : ∀ n : ℕ, X n ω = X 0 ω + (n : ℝ) := by
      intro n
      rw [hsum n]
      congr 1
      calc
        ∑ k ∈ Finset.range n, ξ k ω = ∑ k ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_congr rfl (fun k _ ↦ hξ1 k)
        _ = (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    choose M hM using fun t : ℝ≥0 ↦ exists_nat_renewalCountingProcess_eq X t ω
    have hiff : ∀ (n : ℕ) (t : ℝ≥0), n < M t ↔ X n ω ≤ (t : ℝ) := by
      intro n t
      rw [← hcount n t, hM t, Nat.cast_lt]
    have hres := limsup_count_sub_lil_eq_zero_of_add hxadd hiff
    constructor
    · simpa only [hM, neg_sub, lilNorm, EReal.coe_zero] using hres.1
    · simpa only [hM, neg_sub, lilNorm, EReal.coe_zero] using hres.2

end Kallenberg.Internal.FunctionalConvergence
