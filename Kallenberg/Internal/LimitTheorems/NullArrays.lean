/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.EMetricSpace.Weak
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Auxiliary results ([kallenberg2021], 6.6, 6.8, 6.12, 6.16)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.NullArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.LimitTheorems

/-- A family with values in `[0, 1]` has a product, given by the infimum of its finite products. -/
theorem hasProd_iInf_prod_of_nonneg_le_one {ι : Type*} {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    HasProd f (⨅ s : Finset ι, ∏ i ∈ s, f i) := by
  have hanti : Antitone (fun s : Finset ι ↦ ∏ i ∈ s, f i) := by
    intro s t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun i hi ↦ hf0 i) (fun i hi his ↦ hf1 i)
  have hbdd : BddBelow (Set.range fun s : Finset ι ↦ ∏ i ∈ s, f i) := by
    refine ⟨0, ?_⟩
    rintro y ⟨s, rfl⟩
    exact Finset.prod_nonneg fun i hi ↦ hf0 i
  exact tendsto_atTop_ciInf hanti hbdd

/-- A positive product of factors `1 - c j` with `0 ≤ c j < 1` forces summability of `c`. -/
theorem summable_of_tprod_one_sub_pos {ι : Type*} {c : ι → ℝ≥0}
    (hc : ∀ j, c j < 1) (hP : 0 < ∏' j, (1 - (c j : ℝ))) :
    Summable c := by
  have hpos (j : ι) : 0 < 1 - (c j : ℝ) := sub_pos.mpr (by exact_mod_cast hc j)
  have hprod := hasProd_iInf_prod_of_nonneg_le_one (fun j ↦ (hpos j).le)
    (fun j ↦ by linarith only [((c j).coe_nonneg : (0 : ℝ) ≤ c j)])
  have hbdd : BddBelow (Set.range fun s : Finset ι ↦ ∏ i ∈ s, (1 - (c i : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro y ⟨s, rfl⟩
    exact Finset.prod_nonneg fun i hi ↦ (hpos i).le
  have hpartial (s : Finset ι) : (∏' j, (1 - (c j : ℝ))) ≤
      Real.exp (-∑ j ∈ s, (c j : ℝ)) := by
    have hpartial : (∏' j, (1 - (c j : ℝ))) ≤ ∏ j ∈ s, (1 - (c j : ℝ)) := by
      rw [hprod.tprod_eq]
      exact ciInf_le hbdd s
    apply hpartial.trans
    calc
      (∏ j ∈ s, (1 - (c j : ℝ))) ≤ ∏ j ∈ s, Real.exp (-(c j : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact (hpos i).le
        · intro i hi
          exact Real.one_sub_le_exp_neg _
      _ = Real.exp (∑ j ∈ s, -(c j : ℝ)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-∑ j ∈ s, (c j : ℝ)) := by rw [Finset.sum_neg_distrib]
  rw [← NNReal.summable_coe]
  by_contra hs
  have htop : (∑' j, (c j : ℝ≥0∞)) = ∞ :=
    ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr hs
  have hgt : ENNReal.ofReal (-Real.log (∏' j, (1 - (c j : ℝ)))) <
      ∑' j, (c j : ℝ≥0∞) := by rw [htop]; exact ENNReal.ofReal_lt_top
  rw [ENNReal.tsum_eq_iSup_sum] at hgt
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hgt
  simp_rw [← ENNReal.ofReal_coe_nnreal] at hs
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ (c i).coe_nonneg)] at hs
  have hsreal : -Real.log (∏' j, (1 - (c j : ℝ))) < ∑ j ∈ s, (c j : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff'.mp hs).1
  have hlog := Real.log_le_log hP (hpartial s)
  rw [Real.log_exp] at hlog
  linarith

/-- The two standard bounds for `log (1 - x)` near zero. -/
theorem log_one_sub_bounds {x r : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) (hr : r < 1) :
    -(x / (1 - r)) ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hx1 : x < 1 := lt_of_le_of_lt hxr hr
  have hxpos : 0 < 1 - x := sub_pos.mpr hx1
  have hrpos : 0 < 1 - r := sub_pos.mpr hr
  constructor
  · have hfrac : x / (1 - x) ≤ x / (1 - r) := by
      apply div_le_div_of_nonneg_left hx0 hrpos
      exact sub_le_sub_left hxr 1
    have hlog := Real.one_sub_inv_le_log_of_pos hxpos
    have hid : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by
      field_simp [hxpos.ne']
      ring
    rw [hid] at hlog
    exact (neg_le_neg hfrac).trans hlog
  · have hlog := Real.log_le_sub_one_of_pos hxpos
    linarith

/-- The logarithm of a product of positive factors `1 - c j` is the sum of the logarithms. -/
theorem log_tprod_one_sub {ι : Type*} {c : ι → ℝ≥0}
    (hc : ∀ j, c j < 1) (hs : Summable fun j ↦ (c j : ℝ)) :
    Real.log (∏' j, (1 - (c j : ℝ))) = ∑' j, Real.log (1 - (c j : ℝ)) := by
  have hpos (j : ι) : 0 < 1 - (c j : ℝ) := sub_pos.mpr (by exact_mod_cast hc j)
  have hlog : Summable (fun j ↦ Real.log (1 - (c j : ℝ))) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  rw [← Real.rexp_tsum_eq_tprod hpos hlog, Real.log_exp]

/-- The logarithm of the product is bounded above by minus the sum. -/
theorem log_tprod_one_sub_le {ι : Type*} {c : ι → ℝ≥0}
    (hc : ∀ j, c j < 1) (hs : Summable fun j ↦ (c j : ℝ)) :
    Real.log (∏' j, (1 - (c j : ℝ))) ≤ -∑' j, (c j : ℝ) := by
  rw [log_tprod_one_sub hc hs]
  have hlog : Summable (fun j ↦ Real.log (1 - (c j : ℝ))) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  calc
    (∑' j, Real.log (1 - (c j : ℝ))) ≤ ∑' j, -(c j : ℝ) := by
      apply hlog.tsum_le_tsum _ hs.neg
      intro j
      exact (log_one_sub_bounds (x := (c j : ℝ)) (r := (c j : ℝ)) (c j).coe_nonneg
        le_rfl (by exact_mod_cast hc j)).2
    _ = -∑' j, (c j : ℝ) := tsum_neg

/-- If `a / C` is eventually below `S`, and `a` is eventually above it, for every `C > 1`,
then `S` and `a` have the same finite limit. -/
theorem tendsto_of_scaled_sandwich {a S : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ C : ℝ, 1 < C → ∀ᶠ n in atTop, a n / C ≤ S n ∧ S n ≤ a n)
    (ha : Tendsto a atTop (𝓝 s)) : Tendsto S atTop (𝓝 s) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let C := 1 + δ / (s + 1)
  have hδ0 : 0 < δ / (s + 1) := div_pos hδ (by linarith)
  have hC : 1 < C := by dsimp [C]; linarith
  have hsC : s - δ < s / C := by
    rw [lt_div_iff₀ (by positivity : 0 < C)]
    dsimp [C]
    field_simp
    nlinarith [sq_nonneg δ]
  have hl := (ha.div_const C).eventually_const_lt hsC
  have hu := ha.eventually_lt_const (show s < s + δ by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h C hC).and (hl.and hu))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hb := hN n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩

/-- Negative companion of `tendsto_of_scaled_sandwich`. -/
theorem tendsto_of_neg_scaled_sandwich {S L : ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ C : ℝ, 1 < C → ∀ᶠ n in atTop, -C * S n ≤ L n ∧ L n ≤ -S n)
    (hS : Tendsto S atTop (𝓝 s)) : Tendsto L atTop (𝓝 (-s)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let C := 1 + δ / (s + 1)
  have hδ0 : 0 < δ / (s + 1) := div_pos hδ (by linarith)
  have hC : 1 < C := by dsimp [C]; linarith
  have hsC : s - δ < s / C := by
    rw [lt_div_iff₀ (by positivity : 0 < C)]
    dsimp [C]
    field_simp
    nlinarith [sq_nonneg δ]
  have hsC' : -s - δ < -C * s := by
    dsimp [C]
    have hq : (1 + δ / (s + 1)) * s < s + δ := by
      field_simp
      nlinarith [sq_nonneg δ]
    linarith
  have hSS : Tendsto (fun n ↦ -C * S n) atTop (𝓝 (-C * s)) := by
    simpa only [mul_neg, neg_mul] using (hS.neg).const_mul C
  have hl := hSS.eventually_const_lt hsC'
  have hu := hS.neg.eventually_lt_const (show -s < -s + δ by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h C hC).and (hl.and hu))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hb := hN n hn
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩

/-- The product of `1 - c j` is bounded above by the exponential of minus the extended sum. -/
theorem tprod_one_sub_le_expNeg {ι : Type*} {c : ι → ℝ≥0}
    (hc : ∀ j, c j < 1) : (∏' j, (1 - (c j : ℝ))) ≤
      ENNReal.expNeg (∑' j, (c j : ℝ≥0∞)) := by
  by_cases hs : Summable (fun j ↦ (c j : ℝ))
  · have hpos (j : ι) : 0 < 1 - (c j : ℝ) := sub_pos.mpr (by exact_mod_cast hc j)
    have hlog : Summable (fun j ↦ Real.log (1 - (c j : ℝ))) := by
      simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
    have hP : 0 < ∏' j, (1 - (c j : ℝ)) := by
      rw [← Real.rexp_tsum_eq_tprod hpos hlog]
      exact Real.exp_pos _
    have hle : (∏' j, (1 - (c j : ℝ))) ≤ Real.exp (-∑' j, (c j : ℝ)) := by
      calc
        (∏' j, (1 - (c j : ℝ))) = Real.exp (Real.log (∏' j, (1 - (c j : ℝ)))) :=
          (Real.exp_log hP).symm
        _ ≤ Real.exp (-∑' j, (c j : ℝ)) :=
          Real.exp_le_exp.mpr (log_tprod_one_sub_le hc hs)
    rw [← ENNReal.coe_tsum (f := c) ((NNReal.summable_coe (f := c) (L := SummationFilter.unconditional ι)).mp hs), ENNReal.expNeg_coe]
    simpa only [NNReal.coe_tsum] using hle
  · have htop : (∑' j, (c j : ℝ≥0∞)) = ∞ :=
      ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr hs
    rw [htop, ENNReal.expNeg_top]
    by_contra! hP
    have hsum : Summable (fun j ↦ (c j : ℝ)) :=
      (NNReal.summable_coe (f := c) (L := SummationFilter.unconditional ι)).mpr (summable_of_tprod_one_sub_pos hc hP)
    exact hs hsum

/-- The logarithm of a summable product satisfies the scaled two-sided estimate. -/
theorem log_tprod_one_sub_scaled_bounds {ι : Type*} {c : ι → ℝ≥0}
    (hc : ∀ j, c j < 1) {C : ℝ} (hC : 1 < C)
    (hcr : ∀ j, (c j : ℝ) ≤ (C - 1) / C) (hs : Summable fun j ↦ (c j : ℝ)) :
    -C * (∑' j, (c j : ℝ)) ≤ Real.log (∏' j, (1 - (c j : ℝ))) ∧
      Real.log (∏' j, (1 - (c j : ℝ))) ≤ -∑' j, (c j : ℝ) := by
  have hr : (C - 1) / C < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < C)).2
    linarith
  rw [log_tprod_one_sub hc hs]
  have hlog : Summable (fun j ↦ Real.log (1 - (c j : ℝ))) := by
    simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
  have hscaled : Summable (fun j ↦ -(C * (c j : ℝ))) := by
    simpa only [mul_neg, neg_mul] using hs.neg.mul_left C
  have hCsum : (∑' j, -(C * (c j : ℝ))) = -C * ∑' j, (c j : ℝ) := by
    rw [show (fun j ↦ -(C * (c j : ℝ))) = (fun j ↦ C * (-(c j : ℝ))) from
      funext fun j ↦ by ring, tsum_mul_left, tsum_neg]
    ring
  constructor
  · rw [← hCsum]
    apply hscaled.tsum_le_tsum _ hlog
    intro j
    have hb := (log_one_sub_bounds (x := (c j : ℝ)) (r := (C - 1) / C)
      (c j).coe_nonneg (hcr j) hr).1
    have hCr : (C - 1) / C = 1 - 1 / C := by field_simp
    have hC0 : C ≠ 0 := ne_of_gt (lt_trans zero_lt_one hC)
    have hid : (c j : ℝ) / (1 - (C - 1) / C) = C * (c j : ℝ) := by
      rw [hCr, sub_sub_cancel, one_div]
      field_simp [hC0]
    rw [← hid]
    exact hb
  · calc
      (∑' j, Real.log (1 - (c j : ℝ))) ≤ ∑' j, -(c j : ℝ) := by
        apply hlog.tsum_le_tsum _ hs.neg
        intro j
        exact (log_one_sub_bounds (x := (c j : ℝ)) (r := (c j : ℝ)) (c j).coe_nonneg
          le_rfl (by exact_mod_cast hc j)).2
      _ = -∑' j, (c j : ℝ) := tsum_neg

/-- Summability of `c` is equivalent to positivity of the product of `1 - c j`. -/
theorem summable_iff_tprod_one_sub_pos {ι : Type*} {c : ι → ℝ≥0}
    (hc : ∀ j, c j < 1) :
    (Summable fun j ↦ (c j : ℝ)) ↔ 0 < ∏' j, (1 - (c j : ℝ)) := by
  constructor
  · intro hs
    have hpos (j : ι) : 0 < 1 - (c j : ℝ) := sub_pos.mpr (by exact_mod_cast hc j)
    have hlog : Summable (fun j ↦ Real.log (1 - (c j : ℝ))) := by
      simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hs.neg
    rw [← Real.rexp_tsum_eq_tprod hpos hlog]
    exact Real.exp_pos _
  · intro hP
    exact (NNReal.summable_coe (f := c) (L := SummationFilter.unconditional ι)).mpr
      (summable_of_tprod_one_sub_pos hc hP)

/-- The null-array product/sum comparison, including the infinite-sum endpoint. -/
theorem tendsto_tprod_one_sub_iff_tendsto_tsum_aux {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    (c : (n : ℕ) → ι n → ℝ≥0)
    (hnull : Tendsto (fun n ↦ ⨆ j, min (c n j : ℝ≥0∞) 1) atTop (𝓝 0))
    (s : ℝ≥0∞) :
    Tendsto (fun n ↦ ∏' j, (1 - (c n j : ℝ))) atTop (𝓝 (ENNReal.expNeg s)) ↔
      Tendsto (fun n ↦ ∑' j, (c n j : ℝ≥0∞)) atTop (𝓝 s) := by
  let P : ℕ → ℝ := fun n ↦ ∏' j, (1 - (c n j : ℝ))
  let S : ℕ → ℝ≥0∞ := fun n ↦ ∑' j, (c n j : ℝ≥0∞)
  have hevent (r : ℝ≥0) (hr : 0 < r) (_hr1 : r ≤ 1) : ∀ᶠ n in atTop, ∀ j, c n j < r := by
    have he : ∀ᶠ n in atTop, (⨆ j, min (c n j : ℝ≥0∞) 1) < r :=
      hnull.eventually (Iio_mem_nhds (by exact_mod_cast hr))
    filter_upwards [he] with n hn j
    have hm : min (c n j : ℝ≥0∞) 1 ≤ ⨆ j, min (c n j : ℝ≥0∞) 1 :=
      le_iSup (fun j ↦ min (c n j : ℝ≥0∞) 1) j
    exact_mod_cast (min_lt_iff.mp (hm.trans_lt hn)).resolve_right
      (not_lt_of_ge (by exact_mod_cast _hr1))
  have hone : ∀ᶠ n in atTop, ∀ j, c n j < 1 := hevent 1 zero_lt_one (by simp)
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ P n := by
    filter_upwards [hone] with n hn
    apply tprod_nonneg
    intro j
    exact sub_nonneg.mpr (by exact_mod_cast (hn j).le)
  have hsum_iff (n : ℕ) (hn : ∀ j, c n j < 1) :
      (Summable fun j ↦ (c n j : ℝ)) ↔ 0 < P n := summable_iff_tprod_one_sub_pos hn
  have hscaled (C : ℝ) (hC : 1 < C) : ∀ᶠ n in atTop,
      (Summable fun j ↦ (c n j : ℝ)) →
        -C * (∑' j, (c n j : ℝ)) ≤ Real.log (P n) ∧
          Real.log (P n) ≤ -∑' j, (c n j : ℝ) := by
    have hrpos : 0 < ((C - 1) / C).toNNReal := by
      apply Real.toNNReal_pos.mpr
      exact div_pos (by linarith) (by positivity)
    have hrle : ((C - 1) / C).toNNReal ≤ 1 :=
      Real.toNNReal_le_one.mpr ((div_le_one (by positivity : 0 < C)).2 (by linarith))
    filter_upwards [hone, hevent ((C - 1) / C).toNNReal hrpos hrle] with n hn hnr
    have hr : ((C - 1) / C).toNNReal < 1 := by
      rw [Real.toNNReal_lt_one]
      exact (div_lt_iff₀ (by positivity : 0 < C)).2 (by linarith)
    have hcr : ∀ j, (c n j : ℝ) ≤ (C - 1) / C := by
      intro j
      have hj : c n j < ((C - 1) / C).toNNReal := hnr j
      have hcast : ((C - 1) / C).toNNReal = (C - 1) / C := by
        exact Real.coe_toNNReal _ (div_nonneg (by linarith) (by positivity))
      have hj' : (c n j : ℝ) < ↑((C - 1) / C).toNNReal := by exact_mod_cast hj
      rw [hcast] at hj'
      exact hj'.le
    exact log_tprod_one_sub_scaled_bounds hn hC hcr
  have hevent_top : Tendsto (fun n ↦ ENNReal.expNeg (S n)) atTop (𝓝 0) →
      Tendsto P atTop (𝓝 0) := by
    intro htop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (hnonneg.mono fun n hn ↦ hn)
      (hone.mono fun n hn ↦ tprod_one_sub_le_expNeg hn)
  have hevent_finite {v : ℝ≥0} (hv : 0 ≤ v) :
      Tendsto S atTop (𝓝 v) → Tendsto P atTop (𝓝 (ENNReal.expNeg v)) := by
    intro hS
    have hsum : ∀ᶠ n in atTop, Summable (fun j ↦ (c n j : ℝ)) := by
      have he : ∀ᶠ n in atTop, S n < v + 1 :=
        hS.eventually (Iio_mem_nhds (by exact_mod_cast lt_add_of_pos_right v zero_lt_one))
      filter_upwards [he] with n hn
      exact (NNReal.summable_coe (f := c n) (L := SummationFilter.unconditional (ι n))).mpr
        (ENNReal.tsum_coe_ne_top_iff_summable.1 (ne_top_of_lt hn))
    have hSreal : Tendsto (fun n ↦ ∑' j, (c n j : ℝ)) atTop (𝓝 v.toReal) := by
      have hcomp := (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp hS
      simpa only [Function.comp_def, S, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.coe_ne_top),
        ENNReal.coe_toReal] using hcomp
    have hloglim : Tendsto (fun n ↦ Real.log (P n)) atTop (𝓝 (-v.toReal)) := by
      apply tendsto_of_neg_scaled_sandwich (NNReal.coe_nonneg _) _ hSreal
      intro C hC
      filter_upwards [hscaled C hC, hsum] with n hn hnS
      exact hn hnS
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hloglim
    have hpos : ∀ᶠ n in atTop, 0 < P n := by
      filter_upwards [hone, hsum] with n hn hnS
      exact (hsum_iff n hn).mp hnS
    apply hexp.congr'
    filter_upwards [hpos] with n hn
    exact Real.exp_log hn
  constructor
  · intro hP
    by_cases hs : s = ∞
    · subst s
      apply ENNReal.tendsto_nhds_top
      intro B
      have hsmall : ∀ᶠ n in atTop, P n < Real.exp (-(2 * B)) :=
        hP.eventually (Iio_mem_nhds (Real.exp_pos _))
      filter_upwards [hone, hsmall, hevent (1 / 2) (by norm_num) (by norm_num)] with n hn hPB hhalf
      by_cases hsn : Summable (fun j ↦ (c n j : ℝ))
      · have hB : B < ∑' j, (c n j : ℝ) := by
          have hhalf' : ∀ j, (c n j : ℝ) ≤ 1 / 2 := by
            intro j
            have hj := hhalf j
            norm_num at hj ⊢
            exact_mod_cast hj.le
          have hb' := log_tprod_one_sub_scaled_bounds (C := 2) hn (by norm_num)
            (fun j ↦ by norm_num; exact hhalf' j) hsn
          have hposP := (hsum_iff n hn).mp hsn
          have hPlog := Real.log_lt_log hposP hPB
          rw [Real.log_exp] at hPlog
          dsimp [P] at hPlog
          linarith
        rw [← ENNReal.coe_tsum ((NNReal.summable_coe (f := c n)
          (L := SummationFilter.unconditional (ι n))).mp hsn)]
        exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hB)
      · have htop : (∑' j, (c n j : ℝ≥0∞)) = ∞ :=
          ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr hsn
        rw [htop]
        simp
    · have hexp_pos : 0 < ENNReal.expNeg s := by
        rw [← ENNReal.coe_toNNReal hs, ENNReal.expNeg_coe]
        positivity
      have hp : ∀ᶠ n in atTop, 0 < P n := by
        exact hP.eventually_const_lt hexp_pos
      have hlog : Tendsto (fun n ↦ Real.log (P n)) atTop
          (𝓝 (Real.log (ENNReal.expNeg s))) := by
        have hl := Real.continuousAt_log hexp_pos.ne'
        exact hl.tendsto.comp hP
      have ha : Tendsto (fun n ↦ -Real.log (P n)) atTop (𝓝 s.toReal) := by
        have he : Real.log (ENNReal.expNeg s) = -s.toReal := by
          rw [← ENNReal.coe_toNNReal hs, ENNReal.expNeg_coe, Real.log_exp]
          rfl
        have hn := hlog.neg
        rw [he, neg_neg] at hn
        exact hn
      have hS : Tendsto (fun n ↦ ∑' j, (c n j : ℝ)) atTop (𝓝 s.toReal) := by
        apply tendsto_of_scaled_sandwich (ENNReal.toReal_nonneg) _ ha
        intro C hC
        filter_upwards [hone, hscaled C hC, hp] with n hc hb hnP
        have hb' := hb ((hsum_iff n hc).mpr hnP)
        constructor
        · exact (div_le_iff₀ (by positivity : 0 < C)).2 (by nlinarith [hb'.1])
        · nlinarith [hb'.2]
      let q : ℕ → ℝ≥0 := fun n ↦ ∑' j, c n j
      rw [show s.toReal = (↑s.toNNReal : ℝ) from rfl] at hS
      have hreal : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 (↑s.toNNReal : ℝ)) := by
        simpa only [q, NNReal.coe_tsum] using hS
      have hS' := (NNReal.tendsto_coe).mp hreal
      have hc := (ENNReal.continuous_coe.tendsto s.toNNReal).comp hS'
      rw [ENNReal.coe_toNNReal hs] at hc
      apply hc.congr'
      filter_upwards [hone, hp] with n hn hnP
      exact ENNReal.coe_tsum (NNReal.summable_coe.mp ((hsum_iff n hn).mpr hnP))

  · intro hS
    by_cases hs : s = ∞
    · subst s
      apply hevent_top
      have he : Continuous ENNReal.expNeg := Kallenberg.Internal.LimitTheorems.continuous_extendedExpNeg
      simpa only [Function.comp_def, S, ENNReal.expNeg_top] using he.continuousAt.tendsto.comp hS
    · have hS' : Tendsto S atTop (𝓝 (↑s.toNNReal : ℝ≥0∞)) := by
        rw [← ENNReal.coe_toNNReal hs] at hS
        exact hS
      have hf := hevent_finite (v := s.toNNReal) (ENNReal.toReal_nonneg) hS'
      rw [ENNReal.coe_toNNReal hs] at hf
      exact hf
namespace MeasureTheory

/-- Convergence in distribution to zero implies convergence to zero of the truncated first
absolute moments, with the natural `ENNReal` lower-integral envelope. -/
theorem tendsto_lintegral_min_enorm_one_of_tendstoInDistribution_zero
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    [OpensMeasurableSpace E] [BorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} (hX : ∀ n, AEMeasurable (X n) P)
    (h : TendstoInDistribution X atTop (fun _ : Ω ↦ (0 : E)) (fun _ ↦ P) P) :
    Tendsto (fun n ↦ ∫⁻ ω, min ‖X n ω‖ₑ 1 ∂P) atTop (𝓝 0) := by
  let f : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ min ‖x‖ 1) (by fun_prop) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _
  have hf := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX (by fun_prop)).mp h f
  have hint (n) : Integrable (fun ω ↦ min ‖X n ω‖ 1) P := by
    apply Integrable.of_bound ((hX n).norm.min measurable_const.aemeasurable).aestronglyMeasurable 1
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _
  have heq (n) : (∫⁻ ω, min ‖X n ω‖ₑ 1 ∂P) =
      ENNReal.ofReal (∫ ω, min ‖X n ω‖ 1 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint n)
      (ae_of_all _ fun ω ↦ le_min (norm_nonneg _) zero_le_one)]
    apply lintegral_congr
    intro ω
    simp [← ofReal_norm]
  simp_rw [heq]
  have hf0 : Tendsto (fun n ↦ ∫ ω, min ‖X n ω‖ 1 ∂P) atTop (𝓝 0) := by
    simpa [f] using hf
  simpa using ENNReal.tendsto_ofReal hf0

/-- The scalar estimate controlling an exponential by a truncated norm. -/
theorem min_abs_inner_two_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x t : E) : min |inner ℝ x t| 2 ≤ 2 * max 1 ‖t‖ * min ‖x‖ 1 := by
  have hinner : |inner ℝ x t| ≤ max 1 ‖t‖ * ‖x‖ :=
    (abs_real_inner_le_norm x t).trans (by
      calc
        ‖x‖ * ‖t‖ = ‖t‖ * ‖x‖ := mul_comm _ _
        _ ≤ max 1 ‖t‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  by_cases hx : ‖x‖ ≤ 1
  · rw [min_eq_left hx]
    calc
      min |inner ℝ x t| 2 ≤ |inner ℝ x t| := min_le_left _ _
      _ ≤ max 1 ‖t‖ * ‖x‖ := hinner
      _ ≤ 2 * max 1 ‖t‖ * ‖x‖ := by
        have h := mul_nonneg (le_trans zero_le_one (le_max_left 1 ‖t‖)) (norm_nonneg x)
        linarith
  · have hx' : 1 ≤ ‖x‖ := le_of_not_ge hx
    rw [min_eq_right hx']
    calc
      min |inner ℝ x t| 2 ≤ 2 := min_le_right _ _
      _ ≤ 2 * max 1 ‖t‖ * 1 := by
        have h := le_max_left 1 ‖t‖
        nlinarith

/-- The characteristic-function defect is bounded by a fixed multiple of the truncated first
absolute moment. -/
theorem norm_one_sub_charFun_map_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hX : AEMeasurable X P)
    (t : E) : ‖1 - charFun (P.map X) t‖ ≤
      2 * max 1 ‖t‖ * ∫ ω, min ‖X ω‖ 1 ∂P := by
  have hexp : Integrable (fun ω ↦ Complex.exp (inner ℝ (X ω) t * Complex.I)) P := by
    have hm : Measurable (fun x : E ↦ Complex.exp (inner ℝ x t * Complex.I)) := by fun_prop
    apply Integrable.of_bound (hm.comp_aemeasurable hX).aestronglyMeasurable 1
    exact ae_of_all _ fun ω ↦ by simp [Complex.norm_exp]
  have hmin : Integrable (fun ω ↦ min ‖X ω‖ 1) P := by
    apply Integrable.of_bound (hX.norm.min measurable_const.aemeasurable).aestronglyMeasurable 1
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _
  have hpoint (ω : Ω) : ‖(1 : ℂ) - Complex.exp (inner ℝ (X ω) t * Complex.I)‖ ≤
      2 * max 1 ‖t‖ * min ‖X ω‖ 1 := by
    rw [norm_sub_rev, mul_comm (inner ℝ (X ω) t : ℂ) Complex.I]
    calc
      ‖Complex.exp (Complex.I * (inner ℝ (X ω) t : ℝ)) - 1‖ ≤ min |inner ℝ (X ω) t| 2 := by
        apply le_min
        · simpa only [Real.norm_eq_abs] using
            (Real.norm_exp_I_mul_ofReal_sub_one_le (x := inner ℝ (X ω) t))
        · calc
            ‖Complex.exp (Complex.I * (inner ℝ (X ω) t : ℝ)) - 1‖ ≤
                ‖Complex.exp (Complex.I * (inner ℝ (X ω) t : ℝ))‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
            _ = 2 := by simp [Complex.norm_exp]; norm_num
      _ ≤ 2 * max 1 ‖t‖ * min ‖X ω‖ 1 := min_abs_inner_two_le _ _
  calc
    ‖1 - charFun (P.map X) t‖ = ‖∫ ω, ((1 : ℂ) -
        Complex.exp (inner ℝ (X ω) t * Complex.I)) ∂P‖ := by
      congr 1
      rw [charFun_apply, integral_map hX (by fun_prop),
        integral_sub (integrable_const _) hexp]
      simp
    _ ≤ ∫ ω, ‖(1 : ℂ) - Complex.exp (inner ℝ (X ω) t * Complex.I)‖ ∂P :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, 2 * max 1 ‖t‖ * min ‖X ω‖ 1 ∂P := by
      exact integral_mono_ae ((integrable_const _).sub hexp).norm (hmin.const_mul _)
        (ae_of_all _ hpoint)
    _ = 2 * max 1 ‖t‖ * ∫ ω, min ‖X ω‖ 1 ∂P := integral_const_mul _ _

/-- The real integral of the truncated norm is the `toReal` of lower integral envelope. -/
theorem integral_min_norm_one_eq_toReal {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup E] [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : AEMeasurable X P) :
    (∫ ω, min ‖X ω‖ 1 ∂P) = (∫⁻ ω, min ‖X ω‖ₑ 1 ∂P).toReal := by
  have hmin : Integrable (fun ω ↦ min ‖X ω‖ 1) P := by
    apply Integrable.of_bound (hX.norm.min measurable_const.aemeasurable).aestronglyMeasurable 1
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _
  have heq : (∫⁻ ω, min ‖X ω‖ₑ 1 ∂P) = ENNReal.ofReal (∫ ω, min ‖X ω‖ 1 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hmin
      (ae_of_all _ fun ω ↦ le_min (norm_nonneg _) zero_le_one)]
    apply lintegral_congr
    intro ω
    simp [← ofReal_norm]
  rw [heq, ENNReal.toReal_ofReal]
  exact integral_nonneg fun ω ↦ le_min (norm_nonneg _) zero_le_one

/-- Uniform truncated-mean nullness gives uniform characteristic-function convergence to one. -/
theorem tendsto_iSup_norm_one_sub_charFun_of_tendsto_lintegral {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*}
    {X : (n : ℕ) → ι n → Ω → E} (hX : ∀ n j, AEMeasurable (X n j) P)
    (h : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (t : E) : Tendsto (fun n ↦ ⨆ j, ‖1 - charFun (P.map (X n j)) t‖) atTop (𝓝 0) := by
  let C := 2 * max 1 ‖t‖
  have hC : 0 ≤ C := by positivity
  have hbdd (n) : BddAbove (Set.range fun j ↦ ‖1 - charFun (P.map (X n j)) t‖) := by
    refine ⟨2, ?_⟩
    rintro y ⟨j, rfl⟩
    exact norm_one_sub_charFun_le_two
  have h_sup_ne_top (n) : (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≠ ∞ := by
    apply ne_of_lt
    calc
      (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ 1 := by
        apply iSup_le
        intro j
        calc
          (∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P :=
            lintegral_mono fun ω ↦ min_le_right _ _
          _ = 1 := by simp
      _ < ∞ := by simp
  have hreal := (ENNReal.tendsto_toReal_zero_iff h_sup_ne_top).mpr h
  have hright : Tendsto (fun n ↦ C * (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P).toReal)
      atTop (𝓝 0) := by
    simpa using hreal.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
    (fun n ↦ by
      cases isEmpty_or_nonempty (ι n) with
      | inl he => simp
      | inr he =>
        let j : ι n := Classical.arbitrary _
        exact (norm_nonneg _).trans (le_ciSup (hbdd n) j))
  intro n
  cases isEmpty_or_nonempty (ι n) with
  | inl he => simp
  | inr he =>
    apply ciSup_le
    intro j
    calc
      ‖1 - charFun (P.map (X n j)) t‖ ≤ C * ∫ ω, min ‖X n j ω‖ 1 ∂P :=
        norm_one_sub_charFun_map_le (hX n j) t
      _ = C * (∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P).toReal := by
        rw [integral_min_norm_one_eq_toReal (hX n j)]
      _ ≤ C * (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P).toReal := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact ENNReal.toReal_mono (h_sup_ne_top n)
          (le_iSup (fun j ↦ ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) j)

/-- Pointwise uniform characteristic-function convergence to one implies uniform truncated-mean
nullness. -/
theorem tendsto_iSup_lintegral_min_enorm_one_of_charFun {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*} {X : (n : ℕ) → ι n → Ω → E} (hX : ∀ n j, AEMeasurable (X n j) P)
    (h : ∀ t, Tendsto (fun n ↦ ⨆ j, ‖1 - charFun (P.map (X n j)) t‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) atTop (𝓝 0) := by
  have hsup_ne_top (n) : (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≠ ∞ := by
    apply ne_of_lt
    calc
      (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ 1 := by
        apply iSup_le
        intro j
        calc
          (∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P :=
            lintegral_mono fun ω ↦ min_le_right _ _
          _ = 1 := by simp
      _ < ∞ := by simp
  rw [ENNReal.tendsto_nhds_zero]
  by_contra! hn
  obtain ⟨ε, hε, hfreq⟩ := hn
  obtain ⟨φ, hφ, hf⟩ := extraction_of_frequently_atTop hfreq
  have hεtop : ε ≠ ∞ := ne_top_of_le_ne_top (hsup_ne_top (φ 0)) (hf 0).le
  have hchoice (k : ℕ) : ∃ j, ε / 2 ≤ ∫⁻ ω, min ‖X (φ k) j ω‖ₑ 1 ∂P := by
    obtain ⟨j, hj⟩ := lt_iSup_iff.mp
      ((ENNReal.half_lt_self hε.ne' hεtop).trans (hf k))
    exact ⟨j, hj.le⟩
  choose j hj using hchoice
  let Y : ℕ → Ω → E := fun k ↦ X (φ k) (j k)
  have hY : ∀ k, AEMeasurable (Y k) P := fun k ↦ hX _ _
  have hchar (t : E) : Tendsto (fun k ↦ charFun (P.map (Y k)) t) atTop (𝓝 1) := by
    have hbdd (k : ℕ) : BddAbove (Set.range fun i ↦ ‖1 - charFun (P.map (X k i)) t‖) := by
      refine ⟨2, ?_⟩
      rintro y ⟨i, rfl⟩
      exact norm_one_sub_charFun_le_two
    have hdef : Tendsto (fun k ↦ ‖1 - charFun (P.map (Y k)) t‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((h t).comp hφ.tendsto_atTop) (fun _ ↦ norm_nonneg _)
      intro k
      exact le_ciSup (hbdd (φ k)) (j k)
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_eq_norm, norm_sub_rev] using hdef
  have hdist : TendstoInDistribution Y atTop (fun _ : Ω ↦ (0 : E)) (fun _ ↦ P) P := by
    refine ⟨hY, by fun_prop, ?_⟩
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    simpa using hchar t
  have hzero := tendsto_lintegral_min_enorm_one_of_tendstoInDistribution_zero hY hdist
  have hev := hzero.eventually (Iio_mem_nhds (show 0 < ε / 2 from ENNReal.div_pos_iff.mpr ⟨hε.ne', by simp⟩))
  obtain ⟨k, hk⟩ := hev.exists
  exact (not_le_of_gt hk) (hj k)

/-- Laplace transforms of probability laws are nonnegative. -/
theorem laplaceTransform_map_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ laplaceTransform (P.map X) u := by
  rw [laplaceTransform, integral_map hX (by fun_prop)]
  exact integral_nonneg_of_ae (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)

/-- On the nonnegative orthant, a Laplace transform is at most one. -/
theorem laplaceTransform_map_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    laplaceTransform (P.map X) u ≤ 1 := by
  have hexp : Integrable (fun ω ↦ Real.exp (-inner ℝ u (X ω))) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inner_nonneg_of_nonneg hu hω))
  rw [laplaceTransform, integral_map hX (by fun_prop)]
  calc
    (∫ ω, Real.exp (-inner ℝ u (X ω)) ∂P) ≤ ∫ _, (1 : ℝ) ∂P := by
      apply integral_mono_ae hexp (integrable_const _)
      filter_upwards [hpos] with ω hω
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inner_nonneg_of_nonneg hu hω))
    _ = 1 := by simp

/-- The Laplace defect is controlled by the truncated first absolute moment. -/
theorem one_sub_laplaceTransform_map_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    1 - laplaceTransform (P.map X) u ≤ 2 * max 1 ‖u‖ * ∫ ω, min ‖X ω‖ 1 ∂P := by
  have hexp : Integrable (fun ω ↦ Real.exp (-inner ℝ u (X ω))) P := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inner_nonneg_of_nonneg hu hω))
  have hmu : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ u x) := by fun_prop
  have hmin : Integrable (fun ω ↦ min (inner ℝ u (X ω)) 1) P := by
    apply Integrable.of_bound
      ((hmu.comp_aemeasurable hX).min measurable_const.aemeasurable).aestronglyMeasurable 1
    filter_upwards [hpos] with ω hω
    have hz : 0 ≤ inner ℝ u (X ω) := inner_nonneg_of_nonneg hu hω
    change |min (inner ℝ u (X ω)) 1| ≤ 1
    rw [abs_of_nonneg (le_min hz zero_le_one)]
    exact min_le_right _ _
  have hnorm : Integrable (fun ω ↦ min ‖X ω‖ 1) P := by
    apply Integrable.of_bound (hX.norm.min measurable_const.aemeasurable).aestronglyMeasurable 1
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_right _ _
  calc
    1 - laplaceTransform (P.map X) u = ∫ ω, (1 - Real.exp (-inner ℝ u (X ω))) ∂P := by
      rw [laplaceTransform, integral_map hX (by fun_prop), integral_sub (integrable_const _) hexp]
      simp
    _ ≤ ∫ ω, min (inner ℝ u (X ω)) 1 ∂P := by
      apply integral_mono_ae ((integrable_const _).sub hexp) hmin
      filter_upwards [hpos] with ω hω
      have hz : 0 ≤ inner ℝ u (X ω) := inner_nonneg_of_nonneg hu hω
      change 1 - Real.exp (-inner ℝ u (X ω)) ≤ min (inner ℝ u (X ω)) 1
      apply le_min
      · have he := Real.add_one_le_exp (-inner ℝ u (X ω))
        linarith
      · have he' := Real.exp_pos (-inner ℝ u (X ω))
        linarith
    _ ≤ ∫ ω, 2 * max 1 ‖u‖ * min ‖X ω‖ 1 ∂P := by
      apply integral_mono_ae hmin (hnorm.const_mul _)
      filter_upwards [hpos] with ω hω
      have hz : 0 ≤ inner ℝ u (X ω) := inner_nonneg_of_nonneg hu hω
      calc
        min (inner ℝ u (X ω)) 1 ≤ min |inner ℝ u (X ω)| 2 :=
          min_le_min (le_abs_self _) (by norm_num)
        _ = min |inner ℝ (X ω) u| 2 := by rw [real_inner_comm]
        _ ≤ 2 * max 1 ‖u‖ * min ‖X ω‖ 1 := min_abs_inner_two_le _ _
    _ = 2 * max 1 ‖u‖ * ∫ ω, min ‖X ω‖ 1 ∂P := integral_const_mul _ _

/-- Uniform truncated-mean nullness gives Laplace-transform convergence to one, uniformly in
each row. -/
theorem tendsto_iInf_laplaceTransform_of_tendsto_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ι : ℕ → Type*}
    [∀ n, Nonempty (ι n)] {X : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n j, AEMeasurable (X n j) P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, X n j ω ∈ nonnegOrthant d)
    (h : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    Tendsto (fun n ↦ ⨅ j, laplaceTransform (P.map (X n j)) u) atTop (𝓝 1) := by
  let C := 2 * max 1 ‖u‖
  have hC : 0 ≤ C := by positivity
  have hsup_ne_top (n) : (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≠ ∞ := by
    apply ne_of_lt
    calc
      (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ 1 := by
        apply iSup_le
        intro j
        calc
          (∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P :=
            lintegral_mono fun ω ↦ min_le_right _ _
          _ = 1 := by simp
      _ < ∞ := by simp
  have hreal := (ENNReal.tendsto_toReal_zero_iff hsup_ne_top).mpr h
  have hleft : Tendsto (fun n ↦ 1 - C * (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P).toReal)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hreal.const_mul C)
  have hbdd (n) : BddBelow (Set.range fun j ↦ laplaceTransform (P.map (X n j)) u) := by
    refine ⟨0, ?_⟩
    rintro y ⟨j, rfl⟩
    exact laplaceTransform_map_nonneg (hX n j) u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hleft tendsto_const_nhds
  · intro n
    apply le_ciInf
    intro j
    have hd := one_sub_laplaceTransform_map_le (hX n j) (hpos n j) hu
    have hm := mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (hsup_ne_top n) (le_iSup (fun j ↦
        ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) j)) hC
    rw [integral_min_norm_one_eq_toReal (hX n j)] at hd
    linarith
  · intro n
    exact (ciInf_le (hbdd n) (Classical.arbitrary _)).trans
      (laplaceTransform_map_le_one (hX _ _) (hpos _ _) hu)

/-- Pointwise row-uniform Laplace convergence to one implies uniform truncated-mean nullness. -/
theorem tendsto_iSup_lintegral_min_enorm_one_of_laplaceTransform {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {ι : ℕ → Type*}
    [∀ n, Nonempty (ι n)] {X : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n j, AEMeasurable (X n j) P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, X n j ω ∈ nonnegOrthant d)
    (h : ∀ u ∈ nonnegOrthant d,
      Tendsto (fun n ↦ ⨅ j, laplaceTransform (P.map (X n j)) u) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) atTop (𝓝 0) := by
  have hsup_ne_top (n) : (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≠ ∞ := by
    apply ne_of_lt
    calc
      (⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ 1 := by
        apply iSup_le
        intro j
        calc
          (∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P :=
            lintegral_mono fun ω ↦ min_le_right _ _
          _ = 1 := by simp
      _ < ∞ := by simp
  rw [ENNReal.tendsto_nhds_zero]
  by_contra! hn
  obtain ⟨ε, hε, hfreq⟩ := hn
  obtain ⟨φ, hφ, hf⟩ := extraction_of_frequently_atTop hfreq
  have hεtop : ε ≠ ∞ := ne_top_of_le_ne_top (hsup_ne_top (φ 0)) (hf 0).le
  have hchoice (k : ℕ) : ∃ j, ε / 2 ≤ ∫⁻ ω, min ‖X (φ k) j ω‖ₑ 1 ∂P := by
    obtain ⟨j, hj⟩ := lt_iSup_iff.mp
      ((ENNReal.half_lt_self hε.ne' hεtop).trans (hf k))
    exact ⟨j, hj.le⟩
  choose j hj using hchoice
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ↦ X (φ k) (j k)
  have hY : ∀ k, AEMeasurable (Y k) P := fun k ↦ hX _ _
  have hmeas : MeasurableSet (nonnegOrthant d) := by
    rw [nonnegOrthant]
    rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x i} by ext x; simp]
    exact (isClosed_iInter fun i : Fin d ↦ isClosed_le
      (by fun_prop : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i)).measurableSet
  have hYpos (k : ℕ) : ∀ᵐ x ∂(P.map (Y k)), x ∈ nonnegOrthant d :=
    (ae_map_iff (hY k) hmeas).2 (hpos _ _)
  have hlap {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
      Tendsto (fun k ↦ laplaceTransform (P.map (Y k)) u) atTop (𝓝 1) := by
    have hbdd (k : ℕ) : BddBelow (Set.range fun i ↦ laplaceTransform (P.map (X k i)) u) := by
      refine ⟨0, ?_⟩
      rintro y ⟨i, rfl⟩
      exact laplaceTransform_map_nonneg (hX k i) u
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le ((h u hu).comp hφ.tendsto_atTop)
      tendsto_const_nhds
    · intro k
      exact ciInf_le (hbdd (φ k)) (j k)
    · intro k
      exact laplaceTransform_map_le_one (hY k) (hpos _ _) hu
  have hzero_support : ∀ᵐ x ∂(P.map (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d)))),
      x ∈ nonnegOrthant d := by simp [nonnegOrthant]
  have hdist : TendstoInDistribution Y atTop
      (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ ↦ P) P := by
    refine ⟨hY, by fun_prop, ?_⟩
    apply (Kallenberg.weak_convergence_iff_laplace
      (fun k ↦ ⟨P.map (Y k), inferInstance⟩)
      ⟨P.map (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))), inferInstance⟩ hYpos
      hzero_support).mpr
    intro u hu
    simpa [laplaceTransform] using hlap hu
  have hzero := tendsto_lintegral_min_enorm_one_of_tendstoInDistribution_zero hY hdist
  have hev := hzero.eventually (Iio_mem_nhds
    (show 0 < ε / 2 from ENNReal.div_pos_iff.mpr ⟨hε.ne', by simp⟩))
  obtain ⟨k, hk⟩ := hev.exists
  exact (not_le_of_gt hk) (hj k)

end MeasureTheory

namespace ProbabilityTheory

/-- For independent events, the sum of their probabilities is dominated by minus the logarithm of
the probability that none of them occurs, whenever the latter is positive. -/
theorem tsum_measure_preimage_le_of_iIndepFun {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    {f : ι → Ω → E} (hf : ∀ i, Measurable (f i)) (hind : iIndepFun f P) (B : ι → Set E)
    (hB : ∀ i, MeasurableSet (B i)) (hq : 0 < P.real (⋂ i, (f i ⁻¹' B i)ᶜ)) :
    ∑' i, P (f i ⁻¹' B i) ≤ ENNReal.ofReal (-Real.log (P.real (⋂ i, (f i ⁻¹' B i)ᶜ))) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  have hs : ∑ i ∈ s, P.real (f i ⁻¹' B i) ≤
      -Real.log (P.real (⋂ i, (f i ⁻¹' B i)ᶜ)) := by
    have hsub : (⋂ i, (f i ⁻¹' B i)ᶜ) ⊆ ⋂ i ∈ s, f i ⁻¹' (B i)ᶜ := by
      intro ω hω
      simp only [Set.mem_iInter] at hω ⊢
      intro i hi
      exact hω i
    have hprod := hind.measure_inter_preimage_eq_mul s (sets := fun i ↦ (B i)ᶜ)
      (fun i hi ↦ (hB i).compl)
    have hreal : P.real (⋂ i, (f i ⁻¹' B i)ᶜ) ≤
        Real.exp (-∑ i ∈ s, P.real (f i ⁻¹' B i)) := by
      calc
        P.real (⋂ i, (f i ⁻¹' B i)ᶜ) ≤ P.real (⋂ i ∈ s, f i ⁻¹' (B i)ᶜ) :=
          measureReal_mono hsub
        _ = ∏ i ∈ s, (1 - P.real (f i ⁻¹' B i)) := by
          rw [measureReal_def, hprod, ENNReal.toReal_prod]
          apply Finset.prod_congr rfl
          intro i hi
          exact probReal_compl_eq_one_sub (hf i (hB i))
        _ ≤ ∏ i ∈ s, Real.exp (-P.real (f i ⁻¹' B i)) := by
          apply Finset.prod_le_prod₀
          · intro i hi
            exact sub_nonneg.mpr measureReal_le_one
          · intro i hi
            exact Real.one_sub_le_exp_neg _
        _ = Real.exp (∑ i ∈ s, -P.real (f i ⁻¹' B i)) := (Real.exp_sum _ _).symm
        _ = Real.exp (-∑ i ∈ s, P.real (f i ⁻¹' B i)) := by rw [Finset.sum_neg_distrib]
    have hlog := Real.log_le_log hq hreal
    rw [Real.log_exp] at hlog
    linarith
  rw [← ENNReal.ofReal_toReal ((ENNReal.sum_lt_top.mpr
      (fun i hi ↦ measure_lt_top _ _)).ne),
    ENNReal.toReal_sum (fun i hi ↦ measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hs

/-- For a triangular array of independent events, the extended sums of their probabilities tend
to zero exactly when the measures of their unions do. -/
theorem tendsto_tsum_measure_preimage_iff_tendsto_measure_iUnion_array {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {f : (n : ℕ) → ι n → Ω → E}
    (hf : ∀ n j, Measurable (f n j)) (hind : ∀ n, iIndepFun (f n) P)
    {B : (n : ℕ) → ι n → Set E} (hB : ∀ n j, MeasurableSet (B n j)) :
    Tendsto (fun n ↦ ∑' j, P (f n j ⁻¹' B n j)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ P (⋃ j, f n j ⁻¹' B n j)) atTop (𝓝 0) := by
  constructor
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ ↦ zero_le) (fun _ ↦ measure_iUnion_le _)
  · intro h
    have hreal : Tendsto (fun n ↦ P.real (⋃ j, f n j ⁻¹' B n j)) atTop (𝓝 0) := by
      exact (ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top _ _)).mpr h
    have hno : Tendsto (fun n ↦ P.real (⋂ j, (f n j ⁻¹' B n j)ᶜ)) atTop (𝓝 1) := by
      have heq : (fun n ↦ P.real (⋂ j, (f n j ⁻¹' B n j)ᶜ)) =
          fun n ↦ 1 - P.real (⋃ j, f n j ⁻¹' B n j) := by
        funext n
        rw [← Set.compl_iUnion, probReal_compl_eq_one_sub
          (MeasurableSet.iUnion fun j ↦ hf n j (hB n j))]
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hreal
    have hlog : Tendsto (fun n ↦ -Real.log (P.real (⋂ j, (f n j ⁻¹' B n j)ᶜ)))
        atTop (𝓝 0) := by
      have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hno
      simpa using hl.neg
    have hpos : ∀ᶠ n in atTop, 0 < P.real (⋂ j, (f n j ⁻¹' B n j)ᶜ) :=
      hno.eventually_const_lt zero_lt_one
    have hupper : Tendsto (fun n ↦
        ENNReal.ofReal (-Real.log (P.real (⋂ j, (f n j ⁻¹' B n j)ᶜ)))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hlog
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ zero_le) (hpos.mono fun n hu ↦
        tsum_measure_preimage_le_of_iIndepFun (hf n) (hind n) (B n) (hB n) hu)

/-- For independent nonnegative rows, vanishing sums of strict tail probabilities are equivalent
to convergence in measure of the row suprema to zero. -/
theorem tendsto_tsum_measure_lt_iff_tendstoInMeasure_iSup_nnreal {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : ℕ → Type*}
    [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ≥0}
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) ↔
      TendstoInMeasure P (fun n ω ↦ ⨆ j, (ξ n j ω : ℝ≥0∞)) atTop (fun _ ↦ 0) := by
  have hreal (n j) : Measurable (fun ω ↦ (ξ n j ω : ℝ)) := measurable_coe_nnreal_real.comp (hξ n j)
  have hind' (n) : iIndepFun (fun j ω ↦ (ξ n j ω : ℝ)) P :=
    (hind n).comp (fun _ x ↦ (x : ℝ)) (fun _ ↦ measurable_coe_nnreal_real)
  have hunion (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n ↦ ∑' j, P {ω | r < (ξ n j ω : ℝ)}) atTop (𝓝 0) ↔
        Tendsto (fun n ↦ P (⋃ j, {ω | r < (ξ n j ω : ℝ)})) atTop (𝓝 0) := by
    simpa only [Set.preimage_ofPred_eq] using
      (tendsto_tsum_measure_preimage_iff_tendsto_measure_iUnion_array hreal hind'
        (B := fun _ _ ↦ {x : ℝ | r < x}) (fun _ _ ↦ measurableSet_lt measurable_const
          measurable_id))
  have hstrict_le (n : ℕ) (r : ℝ) (ω : Ω) (h : ∃ j, r < (ξ n j ω : ℝ)) :
      ENNReal.ofReal r ≤ edist (⨆ j, (ξ n j ω : ℝ≥0∞)) 0 := by
    obtain ⟨j, hj⟩ := h
    rw [ENNReal.edist_zero_right]
    have hle : ENNReal.ofReal r ≤ (ξ n j ω : ℝ≥0∞) := by
      simpa using ENNReal.ofReal_le_ofReal hj.le
    exact hle.trans (le_iSup (fun j ↦ (ξ n j ω : ℝ≥0∞)) j)
  have hle_strict (n : ℕ) (r : ℝ) (hr : 0 < r) (ω : Ω)
      (h : ENNReal.ofReal r ≤ edist (⨆ j, (ξ n j ω : ℝ≥0∞)) 0) :
      ∃ j, r / 2 < (ξ n j ω : ℝ) := by
    rw [ENNReal.edist_zero_right] at h
    by_contra! hn
    have hs : (⨆ j, (ξ n j ω : ℝ≥0∞)) ≤ ENNReal.ofReal (r / 2) := by
      apply iSup_le
      intro j
      simpa using ENNReal.ofReal_le_ofReal (hn j)
    have hrr : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (half_lt_self hr)
    exact (not_le_of_gt hrr) (h.trans hs)
  constructor
  · intro h
    apply tendstoInMeasure_of_ne_top
    intro ε hε hεtop
    let r := ε.toReal
    have hr : 0 < r := ENNReal.toReal_pos hε.ne' hεtop
    have hu := (hunion (r / 2) (by positivity)).mp (h (r / 2) (by positivity))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    apply hle_strict n r hr ω
    simpa [r, ENNReal.ofReal_toReal hεtop] using hω
  · intro h ε hε
    apply (hunion ε hε).mpr
    have hu := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω
    exact hstrict_le n ε ω hω

/-- For independent finite real rows, vanishing sums of strict tail probabilities are equivalent
to convergence in measure of the row maxima of absolute values to zero. -/
theorem tendsto_sum_measure_lt_abs_iff_tendstoInMeasure_iSup {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      TendstoInMeasure P (fun n ω ↦ ⨆ j, |ξ n j ω|) atTop (fun _ ↦ 0) := by
  have hunion (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n ↦ ∑' j, P {ω | r < |ξ n j ω|}) atTop (𝓝 0) ↔
        Tendsto (fun n ↦ P (⋃ j, {ω | r < |ξ n j ω|})) atTop (𝓝 0) := by
    simpa only [Set.preimage_ofPred_eq] using
      (tendsto_tsum_measure_preimage_iff_tendsto_measure_iUnion_array hξ hind
        (B := fun _ _ ↦ {x : ℝ | r < |x|}) (fun _ _ ↦ measurableSet_lt measurable_const
          (by fun_prop)))
  have hstrict_le (n : ℕ) (r : ℝ) (ω : Ω) (h : ∃ j, r < |ξ n j ω|) :
      r ≤ ‖(⨆ j, |ξ n j ω|) - 0‖ := by
    obtain ⟨j, hj⟩ := h
    have hj' : |ξ n j ω| ≤ ⨆ j, |ξ n j ω| :=
      le_ciSup (f := fun j : Fin (m n) ↦ |ξ n j ω|) (Finite.bddAbove_range _) j
    have hnonneg : 0 ≤ ⨆ j, |ξ n j ω| := (abs_nonneg _).trans hj'
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact (hj.trans_le hj').le
  have hle_strict (n : ℕ) (r : ℝ) (hr : 0 < r) (ω : Ω)
      (h : r ≤ ‖(⨆ j, |ξ n j ω|) - 0‖) :
      ∃ j, r / 2 < |ξ n j ω| := by
    classical
    cases isEmpty_or_nonempty (Fin (m n)) with
    | inl he => simp at h; linarith
    | inr he =>
      have hnonneg : 0 ≤ ⨆ j, |ξ n j ω| := by
        let j : Fin (m n) := Classical.arbitrary _
        exact (abs_nonneg _).trans (le_ciSup (f := fun j : Fin (m n) ↦ |ξ n j ω|) (Finite.bddAbove_range _) j)
      by_contra! hn
      have hs : (⨆ j, |ξ n j ω|) ≤ r / 2 := ciSup_le hn
      have hreal : ‖(⨆ j, |ξ n j ω|) - 0‖ ≤ r / 2 := by
        rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact hs
      exact (not_le_of_gt (half_lt_self hr)) (h.trans hreal)
  rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h ε hε
    have hu := (hunion (ε / 2) (by positivity)).mp (by
      simpa only [tsum_fintype] using h (ε / 2) (by positivity))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact hle_strict n ε hε ω hω
  · intro h ε hε
    have hu := h ε hε
    have hU : Tendsto (fun n ↦ P (⋃ j, {ω | ε < |ξ n j ω|})) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun _ ↦ zero_le)
      intro n
      apply measure_mono
      intro ω hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω
      exact hstrict_le n ε ω hω
    simpa only [tsum_fintype] using (hunion ε hε).mpr hU

end ProbabilityTheory

/-- The fair Bernoulli law on the two real values `0` and `1`. -/
noncomputable def fairCoinMeasure : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure 0 1 ⟨2⁻¹, by norm_num, by norm_num⟩

/-- The fair coin law is a probability measure. -/
noncomputable instance : IsProbabilityMeasure fairCoinMeasure := by
  unfold fairCoinMeasure
  infer_instance

/-- Two identical copies of a fair Bernoulli variable, scaled by `1 / (n + 1)`, in `ℝ¹`. -/
noncomputable def duplicatedBernoulliArray (_n : ℕ) (_j : Fin 2) (ω : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((1 / ((_n : ℝ) + 1)) * ω)

/-- Every entry of the duplicated Bernoulli array is measurable. -/
theorem measurable_duplicatedBernoulliArray (n : ℕ) (j : Fin 2) :
    Measurable (duplicatedBernoulliArray n j) := by
  have hc : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
      (LinearIsometry.single ℝ (fun _ : Fin 1 ↦ ℝ) 0).continuous
  exact hc.measurable.comp (by fun_prop)

/-- The fair Bernoulli law is concentrated on `0` and `1`. -/
theorem ae_mem_zero_one_fairCoinMeasure : ∀ᵐ ω ∂fairCoinMeasure, ω = 0 ∨ ω = 1 := by
  change ∀ᵐ ω ∂fairCoinMeasure, ω ∈ ({0, 1} : Set ℝ)
  apply (ae_mem_iff_measure_eq (by simp)).2
  simp [fairCoinMeasure]

/-- The duplicated Bernoulli array lies in the nonnegative orthant almost surely. -/
theorem ae_nonneg_duplicatedBernoulliArray (n : ℕ) (j : Fin 2) :
    ∀ᵐ ω ∂fairCoinMeasure, duplicatedBernoulliArray n j ω ∈ nonnegOrthant 1 := by
  filter_upwards [ae_mem_zero_one_fairCoinMeasure] with ω hω
  intro i
  rw [show i = 0 from Subsingleton.elim i 0]
  simp only [duplicatedBernoulliArray, PiLp.single_apply]
  rcases hω with rfl | rfl <;> simp; positivity

/-- Each column of the duplicated Bernoulli array tends almost surely to zero. -/
theorem tendsto_duplicatedBernoulliArray (j : Fin 2) (ω : ℝ) :
    Tendsto (fun n ↦ duplicatedBernoulliArray n j ω) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ω
  have hc : Continuous (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp
      (LinearIsometry.single ℝ (fun _ : Fin 1 ↦ ℝ) 0).continuous
  simp only [zero_mul] at h
  have ht := hc.continuousAt.tendsto.comp h
  have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
    ext i
    simp [PiLp.single_apply]
  rw [h0] at ht
  exact ht

/-- The two entries of row zero of the duplicated Bernoulli array are not independent. -/
theorem not_iIndepFun_duplicatedBernoulliArray_zero :
    ¬ iIndepFun (duplicatedBernoulliArray 0) fairCoinMeasure := by
  intro hind
  have hi := (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).measure_inter_preimage_eq_mul
    {EuclideanSpace.single (0 : Fin 1) 1} {EuclideanSpace.single (0 : Fin 1) 1}
    (measurableSet_singleton _) (measurableSet_singleton _)
  have hpre (j : Fin 2) : duplicatedBernoulliArray 0 j ⁻¹'
      {EuclideanSpace.single (0 : Fin 1) 1} = {1} := by
    ext ω
    simp only [duplicatedBernoulliArray, Nat.cast_zero, zero_add, div_one, one_mul,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
      simpa [PiLp.single_apply] using h0
    · intro h
      rw [h]
  rw [hpre, hpre, Set.inter_self] at hi
  have hp : fairCoinMeasure {1} = 2⁻¹ := by
    norm_num [fairCoinMeasure, ProbabilityTheory.bernoulliMeasure_apply]
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by norm_num]
    congr 1
    apply Subtype.ext
    norm_num [unitInterval.coe_toNNReal]
  rw [hp] at hi
  have hreal := congrArg ENNReal.toReal hi
  norm_num at hreal

/-- Every column of the duplicated Bernoulli array tends in distribution to zero. -/
theorem tendstoInDistribution_duplicatedBernoulliArray (j : Fin 2) :
    TendstoInDistribution (fun n ω ↦ duplicatedBernoulliArray n j ω) atTop
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ ↦ fairCoinMeasure) fairCoinMeasure := by
  apply tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (measurable_duplicatedBernoulliArray n j).aemeasurable) (by fun_prop)
  exact ae_of_all _ fun ω ↦ tendsto_duplicatedBernoulliArray j ω

/-- The row suprema of the characteristic-function defects of the duplicated Bernoulli array
converge to zero at every frequency. -/
theorem tendsto_iSup_norm_one_sub_charFun_duplicatedBernoulliArray
    (t : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun n ↦ ⨆ j, ‖1 - charFun
      (fairCoinMeasure.map (duplicatedBernoulliArray n j)) t‖) atTop (𝓝 0) := by
  have hchar : Tendsto (fun n ↦ charFun
      (fairCoinMeasure.map (duplicatedBernoulliArray n 0)) t) atTop (𝓝 1) := by
    have h := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
      (tendstoInDistribution_duplicatedBernoulliArray 0).tendsto t
    simpa using h
  have hzero : Tendsto (fun n ↦ ‖(1 : ℂ) - charFun
      (fairCoinMeasure.map (duplicatedBernoulliArray n 0)) t‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub hchar).norm
  apply hzero.congr'
  filter_upwards [] with n
  rw [show (fun j : Fin 2 ↦ ‖1 - charFun
      (fairCoinMeasure.map (duplicatedBernoulliArray n j)) t‖) =
    (fun _ : Fin 2 ↦ ‖1 - charFun
      (fairCoinMeasure.map (duplicatedBernoulliArray n 0)) t‖) from rfl]
  simp

/-- The laws of the duplicated Bernoulli array are supported on the nonnegative orthant. -/
theorem ae_nonneg_map_duplicatedBernoulliArray (n : ℕ) (j : Fin 2) :
    ∀ᵐ x ∂(fairCoinMeasure.map (duplicatedBernoulliArray n j)), x ∈ nonnegOrthant 1 := by
  have hmeas : MeasurableSet (nonnegOrthant 1) := by
    rw [nonnegOrthant]
    rw [show {x : EuclideanSpace ℝ (Fin 1) | ∀ i, 0 ≤ x i} =
      ⋂ i : Fin 1, {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x i} by ext x; simp]
    exact (isClosed_iInter fun i : Fin 1 ↦ isClosed_le
      (by fun_prop : Continuous fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ))
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 ↦ ℝ) i)).measurableSet
  exact (ae_map_iff (measurable_duplicatedBernoulliArray n j).aemeasurable hmeas).2
    (ae_nonneg_duplicatedBernoulliArray n j)

/-- The row infima of the Laplace transforms of the duplicated Bernoulli array converge to one
at every point of the nonnegative orthant. -/
theorem tendsto_iInf_laplaceTransform_duplicatedBernoulliArray
    (u : EuclideanSpace ℝ (Fin 1)) (hu : u ∈ nonnegOrthant 1) :
    Tendsto (fun n ↦ ⨅ j, laplaceTransform
      (fairCoinMeasure.map (duplicatedBernoulliArray n j)) u) atTop (𝓝 1) := by
  have hzero : ∀ᵐ x ∂(fairCoinMeasure.map
      (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1)))), x ∈ nonnegOrthant 1 := by
    simp [nonnegOrthant]
  have h := (Kallenberg.weak_convergence_iff_laplace
    (fun n ↦ ⟨fairCoinMeasure.map (duplicatedBernoulliArray n 0), inferInstance⟩)
    ⟨fairCoinMeasure.map (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))), inferInstance⟩
    (fun n ↦ ae_nonneg_map_duplicatedBernoulliArray n 0) hzero).mp
      (tendstoInDistribution_duplicatedBernoulliArray 0).tendsto u hu
  have h' : Tendsto (fun n ↦ laplaceTransform
      (fairCoinMeasure.map (duplicatedBernoulliArray n 0)) u) atTop (𝓝 1) := by
    simpa [laplaceTransform] using h
  apply h'.congr'
  filter_upwards [] with n
  rw [show (fun j : Fin 2 ↦ laplaceTransform
      (fairCoinMeasure.map (duplicatedBernoulliArray n j)) u) =
    (fun _ : Fin 2 ↦ laplaceTransform
      (fairCoinMeasure.map (duplicatedBernoulliArray n 0)) u) from rfl]
  simp

end Kallenberg.Internal.LimitTheorems
