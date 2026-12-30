/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Kallenberg.Internal.ErgodicTheory.MulLogPow

/-! # From a tail estimate to an inequality in `L log^r L`

If `s P{X > 2s} ≤ ∫_{Y > s} Y` for every `s ≥ 0`, then the integral of `X (log₊ X)^r` is bounded by
a constant times `1` plus the integral of `Y (log₊ Y)^(r+1)`, with a constant that depends only on
`r ≥ 0`: see `lintegral_mulLogPow_le_of_tail`. This is how the maximal ergodic lemma gives the
maximum inequality in `L log^r L`, at the cost of one logarithm. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Pointwise bounds and one-dimensional integrals -/

private theorem log_two_lt_one : Real.log 2 < 1 :=
  Real.log_two_lt_d9.trans (by norm_num)

/-- For `x ≤ 2`, one has `x (log₊ x)^r ≤ 2`, since `log 2 < 1`. -/
private theorem mulLogPow_le_two_of_le_two {r : ℝ} (hr : 0 ≤ r) {x : ℝ≥0∞} (hx : x ≤ 2) :
    ENNReal.mulLogPow r x ≤ 2 := by
  have hlog_le_one : (ENNReal.log x).toENNReal ≤ 1 := by
    have hxlog : ENNReal.log x ≤ ENNReal.log 2 := ENNReal.log_le_log hx
    have hlog2 : ENNReal.log 2 = ((Real.log 2 : ℝ) : EReal) := by
      have := ENNReal.log_ofReal_of_pos (x := (2 : ℝ)) (by norm_num)
      simpa using this
    have hlt : ENNReal.log x < (1 : EReal) := by
      rw [hlog2] at hxlog
      exact hxlog.trans_lt (EReal.coe_lt_coe_iff.mpr log_two_lt_one)
    have hle := EReal.toENNReal_le_toENNReal hlt.le
    have h1 : EReal.toENNReal (1 : EReal) = 1 := by
      have h1' : (1 : EReal) = ((1 : ℝ) : EReal) := by norm_num
      rw [h1', EReal.real_coe_toENNReal]
      simp
    rwa [h1] at hle
  have hpow : (ENNReal.log x).toENNReal ^ r ≤ 1 := ENNReal.rpow_le_one hlog_le_one hr
  calc
    ENNReal.mulLogPow r x = x * (ENNReal.log x).toENNReal ^ r := rfl
    _ ≤ x * 1 := mul_le_mul' le_rfl hpow
    _ = x := mul_one x
    _ ≤ 2 := hx

/-- The value `x (log₊ x)^r` is at most `2` plus twice the integral of `(1 + log t)^r` over
`1 < t < x`. -/
private theorem mulLogPow_le_integral_indicator (x : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.mulLogPow r x ≤ 2 + 2 *
      ∫⁻ t in Set.Ioi (1 : ℝ),
        ENNReal.ofReal ((1 + Real.log t) ^ r) *
          ({t : ℝ | ENNReal.ofReal t < x}.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume := by
  by_cases hx2 : x ≤ 2
  · calc
      ENNReal.mulLogPow r x ≤ 2 := mulLogPow_le_two_of_le_two hr hx2
      _ = 2 + 0 := by simp
      _ ≤ 2 + 2 * ∫⁻ t in Set.Ioi (1 : ℝ),
            ENNReal.ofReal ((1 + Real.log t) ^ r) *
              ({t : ℝ | ENNReal.ofReal t < x}.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume := by
          gcongr
          positivity
  have hx_gt_two : (2 : ℝ≥0∞) < x := lt_of_not_ge hx2
  by_cases hx : x = ⊤
  · subst hx
    let S : Set ℝ := {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}
    let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((1 + Real.log t) ^ r) *
      S.indicator (fun _ => (1 : ℝ≥0∞)) t
    have hle : (∫⁻ t in Set.Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂volume) ≤
        ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have hlog_pos : 0 < Real.log t := Real.log_pos ht
      have hpow : (1 : ℝ) ≤ (1 + Real.log t) ^ r := by
        exact Real.one_le_rpow (by linarith) hr
      have hind : S.indicator (fun _ => (1 : ℝ≥0∞)) t = 1 := by
        simp [S]
      dsimp only [g]
      rw [hind, mul_one]
      simpa using ENNReal.ofReal_le_ofReal hpow
    have hvol1 : (∫⁻ t in Set.Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂volume) = ⊤ := by
      rw [setLIntegral_one, Real.volume_Ioi]
    have hL : ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume = ⊤ := by
      have hstep : (⊤ : ℝ≥0∞) ≤ ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
        rw [← hvol1]
        exact hle
      exact top_le_iff.mp hstep
    rw [mulLogPow_top hr]
    have hmul : 2 * ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume = ⊤ := by
      rw [hL, ENNReal.mul_top]
      norm_num
    rw [hmul]
    simp
  have hx_ne_top : x ≠ ⊤ := hx
  let a : ℝ := x.toReal
  have hax : ENNReal.ofReal a = x := ENNReal.ofReal_toReal hx_ne_top
  have ha_two : 2 < a := by
    have h := ENNReal.toReal_lt_toReal (by simp) hx_ne_top |>.mpr hx_gt_two
    simpa [a] using h
  have ha_pos : 0 < a := by linarith
  have ha_one : 1 < a := by linarith
  let S : Set ℝ := {t : ℝ | ENNReal.ofReal t < x}
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((1 + Real.log t) ^ r) *
    S.indicator (fun _ => (1 : ℝ≥0∞)) t
  have hreal_log_nonneg : 0 ≤ Real.log a := Real.log_nonneg ha_one.le
  have hlog_pos : 0 < Real.log a := Real.log_pos ha_one
  have hlow1 : ENNReal.ofReal ((Real.log a) ^ r) * volume (Set.Ioo (a / 2) a) ≤
      ∫⁻ t in Set.Ioo (a / 2) a, g t ∂volume := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have ht_one : 1 < t := by
      have : 1 < a / 2 := by linarith
      exact lt_trans this ht.1
    have hta : t < a := ht.2
    have hmemS : t ∈ S := by
      change ENNReal.ofReal t < x
      rw [← hax]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith : 0 ≤ t)).mpr hta
    have hlog_t : Real.log (a / 2) ≤ Real.log t :=
      Real.log_le_log (by positivity) ht.1.le
    have hlog_div : Real.log (a / 2) = Real.log a - Real.log 2 :=
      Real.log_div (ne_of_gt ha_pos) (by norm_num)
    have hlog_a_le : Real.log a ≤ 1 + Real.log t := by
      have hsub : 1 - Real.log 2 ≥ 0 := by linarith [log_two_lt_one]
      rw [hlog_div] at hlog_t
      linarith
    have hpow : (Real.log a) ^ r ≤ (1 + Real.log t) ^ r :=
      Real.rpow_le_rpow hreal_log_nonneg hlog_a_le hr
    dsimp only [g]
    rw [Set.indicator_of_mem hmemS, mul_one]
    exact ENNReal.ofReal_le_ofReal hpow
  have hlow2 : (∫⁻ t in Set.Ioo (a / 2) a, g t ∂volume) ≤
      ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
    refine lintegral_mono_set fun t ht => ?_
    have : 1 < a / 2 := by linarith
    exact lt_trans this ht.1
  have hvol : volume (Set.Ioo (a / 2) a) = ENNReal.ofReal (a / 2) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hlow : ENNReal.ofReal ((Real.log a) ^ r) * ENNReal.ofReal (a / 2) ≤
      ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
    rw [← hvol]
    exact hlow1.trans hlow2
  have hLHS : ENNReal.mulLogPow r x = ENNReal.ofReal (a * (Real.log a) ^ r) := by
    rw [← hax]
    have hpos := mulLogPow_ofReal hr (by linarith : 0 ≤ a)
    rw [hpos]
    congr 2
    rw [Real.posLog, max_eq_right (le_of_lt hlog_pos)]
  have hRHS : ENNReal.ofReal (a * (Real.log a) ^ r) =
      2 * (ENNReal.ofReal ((Real.log a) ^ r) * ENNReal.ofReal (a / 2)) := by
    have hpp : 0 ≤ (Real.log a) ^ r := Real.rpow_nonneg hreal_log_nonneg r
    have hprod : ENNReal.ofReal ((Real.log a) ^ r) * ENNReal.ofReal (a / 2) =
        ENNReal.ofReal ((Real.log a) ^ r * (a / 2)) := by
      rw [ENNReal.ofReal_mul hpp]
    rw [hprod]
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc
    ENNReal.mulLogPow r x = ENNReal.ofReal (a * (Real.log a) ^ r) := hLHS
    _ = 2 * (ENNReal.ofReal ((Real.log a) ^ r) * ENNReal.ofReal (a / 2)) := hRHS
    _ ≤ 2 * ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
        gcongr
    _ ≤ 2 + 2 * ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
        calc
          2 * ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume
              = 0 + 2 * ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by simp
          _ ≤ 2 + 2 * ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
              gcongr
              positivity

/-- For a finite `y`, the integral of `(1 + log t)^r / t` over `1 < t < 2 y` is at most
`(1 + log₊ (2 y))^r log₊ (2 y)`. -/
private theorem lintegral_log_indicator_halflt_le (r : ℝ) (hr : 0 ≤ r) {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    ∫⁻ t in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
        ({t : ℝ | ENNReal.ofReal (t / 2) < y}.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume
    ≤ ENNReal.ofReal ((1 + Real.posLog (2 * y.toReal)) ^ r * Real.posLog (2 * y.toReal)) := by
  let b : ℝ := 2 * y.toReal
  let S : Set ℝ := {t : ℝ | ENNReal.ofReal (t / 2) < y}
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy
  have hSmeas : MeasurableSet S := by
    exact measurableSet_lt
      (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const
  have hind_eq : ∀ t : ℝ,
      ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (S.indicator (fun _ => (1 : ℝ≥0∞)) t) =
        S.indicator (fun t => ENNReal.ofReal (((1 + Real.log t) ^ r) / t)) t := by
    intro t
    by_cases h : t ∈ S <;> simp [h]
  by_cases hb : (1 : ℝ) < b
  · -- the interesting case: the interval is `(1, b)`
    have hset : S ∩ Set.Ioi (1 : ℝ) = Set.Ioo (1 : ℝ) b := by
      ext t
      constructor
      · rintro ⟨htS, ht1⟩
        change ENNReal.ofReal (t / 2) < y at htS
        rw [Set.mem_Ioi] at ht1
        have hhalf_nonneg : 0 ≤ t / 2 := by linarith
        have hlt_real : t / 2 < y.toReal := by
          rw [← hy_eq] at htS
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hhalf_nonneg).mp htS
        exact ⟨ht1, by dsimp [b]; linarith⟩
      · rintro ⟨ht1, htb⟩
        refine ⟨?_, ht1⟩
        change ENNReal.ofReal (t / 2) < y
        rw [← hy_eq]
        have hhalf_nonneg : 0 ≤ t / 2 := by linarith
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hhalf_nonneg).mpr
          (by dsimp [b] at htb; linarith)
    have hstep1 : ∫⁻ t in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (S.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume =
        ∫⁻ t in Set.Ioo (1 : ℝ) b, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) ∂volume := by
      simp_rw [hind_eq]
      rw [setLIntegral_indicator hSmeas, hset]
    let C : ℝ := (1 + Real.log b) ^ r
    have hlogb_pos : 0 < Real.log b := Real.log_pos hb
    have hC_nonneg : 0 ≤ C := Real.rpow_nonneg (by linarith [hlogb_pos]) r
    have hC_eq : C = (1 + Real.posLog b) ^ r := by
      dsimp [C]
      rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith : 0 < b)]; linarith)]
    have hbound : ∀ t ∈ Set.Ioo (1 : ℝ) b,
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) ≤
          ENNReal.ofReal C * ENNReal.ofReal (t⁻¹) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_le : Real.log t ≤ Real.log b := Real.log_le_log ht_pos ht.2.le
      have hbase_pos : 0 ≤ 1 + Real.log t := by
        have := Real.log_pos ht.1
        linarith
      have hpow_le : (1 + Real.log t) ^ r ≤ C := by
        exact Real.rpow_le_rpow hbase_pos (by linarith [hlog_le]) hr
      have hdiv_le : ((1 + Real.log t) ^ r) / t ≤ C / t :=
        div_le_div_of_nonneg_right hpow_le ht_pos.le
      have hdiv_eq : C / t = C * t⁻¹ := by rw [div_eq_mul_inv]
      rw [hdiv_eq] at hdiv_le
      have hC_nonneg' : 0 ≤ C := hC_nonneg
      have hof := ENNReal.ofReal_le_ofReal hdiv_le
      rw [ENNReal.ofReal_mul hC_nonneg'] at hof
      exact hof
    have hconst_mul : ∫⁻ t in Set.Ioo (1 : ℝ) b,
        ENNReal.ofReal C * ENNReal.ofReal (t⁻¹) ∂volume =
        ENNReal.ofReal C * ∫⁻ t in Set.Ioo (1 : ℝ) b, ENNReal.ofReal (t⁻¹) ∂volume :=
      lintegral_const_mul'' (μ := volume.restrict (Set.Ioo (1 : ℝ) b)) (ENNReal.ofReal C)
        ((ENNReal.measurable_ofReal.comp measurable_inv).aemeasurable)
    have hstep2 : ∫⁻ t in Set.Ioo (1 : ℝ) b,
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) ∂volume ≤
        ENNReal.ofReal C * ∫⁻ t in Set.Ioo (1 : ℝ) b, ENNReal.ofReal (t⁻¹) ∂volume := by
      exact (setLIntegral_mono' measurableSet_Ioo hbound).trans_eq hconst_mul
    have hInv_int : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc (1 : ℝ) b) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (1 : ℝ) ≤ b)]
      refine intervalIntegral.intervalIntegrable_inv (f := id) ?_ continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ b)] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact ne_of_gt hx_pos
    have hInv_Ioo : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioo (1 : ℝ) b) volume :=
      (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun t : ℝ => t⁻¹)).mp hInv_int
    have hInv_lint : ∫⁻ t in Set.Ioo (1 : ℝ) b, ENNReal.ofReal (t⁻¹) ∂volume =
        ENNReal.ofReal (Real.log b) := by
      have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioo (1 : ℝ) b), (0 : ℝ) ≤ t⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact inv_nonneg.mpr (le_of_lt (by linarith [ht.1]))
      rw [← ofReal_integral_eq_lintegral_ofReal hInv_Ioo hnn]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ b)]
      rw [integral_inv_of_pos one_pos (by linarith : (0 : ℝ) < b)]
      simp
    have hposLog_b : Real.posLog b = Real.log b := by
      rw [Real.posLog_eq_log]
      rw [abs_of_pos (by linarith : (0 : ℝ) < b)]
      linarith
    calc
      ∫⁻ t in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
            (S.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume
          = ∫⁻ t in Set.Ioo (1 : ℝ) b, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) ∂volume := hstep1
      _ ≤ ENNReal.ofReal C * ∫⁻ t in Set.Ioo (1 : ℝ) b, ENNReal.ofReal (t⁻¹) ∂volume := hstep2
      _ = ENNReal.ofReal C * ENNReal.ofReal (Real.log b) := by rw [hInv_lint]
      _ = ENNReal.ofReal (C * Real.log b) := by rw [ENNReal.ofReal_mul hC_nonneg]
      _ = ENNReal.ofReal ((1 + Real.posLog (2 * y.toReal)) ^ r * Real.posLog (2 * y.toReal)) := by
          change ENNReal.ofReal (C * Real.log b) =
            ENNReal.ofReal ((1 + Real.posLog b) ^ r * Real.posLog b)
          rw [hposLog_b]
  · -- the interval is empty
    have hzero : ∀ t ∈ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (S.indicator (fun _ => (1 : ℝ≥0∞)) t) = 0 := by
      intro t ht
      have ht1 : 1 < t := ht
      have hnotS : t ∉ S := by
        change ¬ ENNReal.ofReal (t / 2) < y
        intro hmem
        change ENNReal.ofReal (t / 2) < y at hmem
        have hhalf_nonneg : 0 ≤ t / 2 := by linarith
        rw [← hy_eq] at hmem
        have hlt_real : t / 2 < y.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hhalf_nonneg).mp hmem
        have : t < b := by dsimp [b]; linarith
        linarith
      simp [hnotS]
    have hzero_int : ∫⁻ t in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (S.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume = 0 := by
      exact lintegral_eq_zero_of_ae_eq_zero
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hzero t ht)
    rw [hzero_int]
    positivity

/-- For real `y ≥ 0`, the product `y (1 + log₊ (2 y))^r log₊ (2 y)` is at most a constant times
`e + y (log₊ y)^(r+1)`. -/
private theorem mul_posLog_halflt_le {r : ℝ} (hr : 0 ≤ r) {y : ℝ} (hy : 0 ≤ y) :
    y * (1 + Real.posLog (2 * y)) ^ r * Real.posLog (2 * y) ≤
      3 ^ (r + 1) * (Real.exp 1 + y * Real.posLog y ^ (r + 1)) := by
  have h3 : 0 ≤ (3 : ℝ) ^ (r + 1) := Real.rpow_nonneg (by norm_num) (r + 1)
  by_cases hye : y ≤ Real.exp 1
  · have hposLog_le_two : Real.posLog (2 * y) ≤ 2 := by
      have hmono : Real.posLog (2 * y) ≤ Real.posLog (2 * Real.exp 1) :=
        Real.posLog_le_posLog (by linarith) (by linarith)
      have h2e_pos : (1 : ℝ) ≤ |2 * Real.exp 1| := by
        rw [abs_of_pos (by positivity)]
        nlinarith [Real.exp_one_gt_d9]
      have hval_le : Real.posLog (2 * Real.exp 1) ≤ 2 := by
        rw [Real.posLog_eq_log h2e_pos]
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt (Real.exp_pos 1))]
        rw [Real.log_exp]
        linarith [log_two_lt_one]
      linarith
    have hbase_le : 1 + Real.posLog (2 * y) ≤ 3 := by linarith
    have hbase_nonneg : 0 ≤ 1 + Real.posLog (2 * y) := by
      have := Real.posLog_nonneg (x := 2 * y)
      linarith
    have hpow : (1 + Real.posLog (2 * y)) ^ r ≤ (3 : ℝ) ^ r :=
      Real.rpow_le_rpow hbase_nonneg hbase_le hr
    have hpow_nonneg : 0 ≤ (1 + Real.posLog (2 * y)) ^ r :=
      Real.rpow_nonneg hbase_nonneg r
    have h3pow_nonneg : 0 ≤ (3 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) r
    have hL_le : y * (1 + Real.posLog (2 * y)) ^ r * Real.posLog (2 * y) ≤
        Real.exp 1 * (3 : ℝ) ^ r * 2 := by
      have h1 : y * (1 + Real.posLog (2 * y)) ^ r ≤ Real.exp 1 * (3 : ℝ) ^ r :=
        mul_le_mul hye hpow hpow_nonneg (by positivity)
      exact mul_le_mul h1 hposLog_le_two (Real.posLog_nonneg) (by positivity)
    have hconst : (3 : ℝ) ^ (r + 1) = (3 : ℝ) ^ r * 3 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    have h2_3 : Real.exp 1 * (3 : ℝ) ^ r * 2 ≤ Real.exp 1 * (3 : ℝ) ^ r * 3 := by
      nlinarith [Real.exp_pos 1, h3pow_nonneg]
    have hRHS_ge : Real.exp 1 * (3 : ℝ) ^ r * 3 ≤
        3 ^ (r + 1) * (Real.exp 1 + y * Real.posLog y ^ (r + 1)) := by
      rw [hconst]
      have hterm : 0 ≤ y * Real.posLog y ^ (r + 1) := by
        have : 0 ≤ Real.posLog y ^ (r + 1) := Real.rpow_nonneg Real.posLog_nonneg (r + 1)
        positivity
      nlinarith [Real.exp_pos 1, h3pow_nonneg, hterm]
    exact hL_le.trans (h2_3.trans hRHS_ge)
  · have hy_gt_e : Real.exp 1 < y := lt_of_not_ge hye
    have hy_gt_one : 1 < y := by
      nlinarith [Real.exp_one_gt_d9]
    have hy_pos : 0 < y := by linarith
    have hlogy_pos : 0 < Real.log y := Real.log_pos hy_gt_one
    have hposLog_y : Real.posLog y = Real.log y := by
      rw [Real.posLog_eq_log]
      rw [abs_of_pos hy_pos]
      linarith
    have hlogy_gt_one : 1 < Real.log y := by
      have hy_pos' : 0 < Real.exp 1 := Real.exp_pos 1
      have := Real.log_lt_log hy_pos' hy_gt_e
      rwa [Real.log_exp] at this
    have htwoy_gt_one : 1 < 2 * y := by linarith
    have hposLog_2y : Real.posLog (2 * y) = Real.log (2 * y) := by
      rw [Real.posLog_eq_log]
      rw [abs_of_pos (by positivity)]
      linarith
    have hlog2y : Real.log (2 * y) = Real.log 2 + Real.log y :=
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hy_pos)
    have hlog2_lt_one : Real.log 2 < 1 := log_two_lt_one
    have hlog2_le_logy : Real.log 2 ≤ Real.log y := by linarith
    have hbase_le : 1 + Real.posLog (2 * y) ≤ 3 * Real.posLog y := by
      rw [hposLog_2y, hlog2y, hposLog_y]
      linarith
    have hposLog_le : Real.posLog (2 * y) ≤ 3 * Real.posLog y := by
      rw [hposLog_2y, hlog2y, hposLog_y]
      linarith
    have hbase_nonneg : 0 ≤ 1 + Real.posLog (2 * y) := by
      have := Real.posLog_nonneg (x := 2 * y)
      linarith
    have h3logy_nonneg : 0 ≤ 3 * Real.posLog y := by nlinarith [Real.posLog_nonneg (x := y)]
    have hpow : (1 + Real.posLog (2 * y)) ^ r ≤ (3 * Real.posLog y) ^ r :=
      Real.rpow_le_rpow hbase_nonneg hbase_le hr
    have hpow_eq : (3 * Real.posLog y) ^ r = (3 : ℝ) ^ r * Real.posLog y ^ r :=
      Real.mul_rpow (by norm_num) (Real.posLog_nonneg)
    have h3r_nonneg : 0 ≤ (3 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) r
    have hposLog_y_nonneg : 0 ≤ Real.posLog y := Real.posLog_nonneg
    have hL_le : y * (1 + Real.posLog (2 * y)) ^ r * Real.posLog (2 * y) ≤
        y * ((3 : ℝ) ^ r * Real.posLog y ^ r) * (3 * Real.posLog y) := by
      have h1 : y * (1 + Real.posLog (2 * y)) ^ r ≤ y * ((3 : ℝ) ^ r * Real.posLog y ^ r) := by
        rw [← hpow_eq]
        exact mul_le_mul_of_nonneg_left hpow hy
      exact mul_le_mul h1 hposLog_le (Real.posLog_nonneg) (by positivity)
    have h3pow : y * ((3 : ℝ) ^ r * Real.posLog y ^ r) * (3 * Real.posLog y) =
        (3 : ℝ) ^ (r + 1) * (y * Real.posLog y ^ (r + 1)) := by
      have hconst : (3 : ℝ) ^ (r + 1) = (3 : ℝ) ^ r * 3 := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
      rw [hconst]
      have hpow_add : Real.posLog y ^ (r + 1) = Real.posLog y ^ r * Real.posLog y := by
        rw [Real.rpow_add (by linarith : (0 : ℝ) < Real.posLog y), Real.rpow_one]
      rw [hpow_add]
      ring
    have hterm_nonneg : 0 ≤ y * Real.posLog y ^ (r + 1) := by
      have : 0 ≤ Real.posLog y ^ (r + 1) := Real.rpow_nonneg Real.posLog_nonneg (r + 1)
      positivity
    have hRHS_ge : (3 : ℝ) ^ (r + 1) * (y * Real.posLog y ^ (r + 1)) ≤
        3 ^ (r + 1) * (Real.exp 1 + y * Real.posLog y ^ (r + 1)) := by
      gcongr
      linarith [Real.exp_pos 1]
    calc
      y * (1 + Real.posLog (2 * y)) ^ r * Real.posLog (2 * y)
          ≤ y * ((3 : ℝ) ^ r * Real.posLog y ^ r) * (3 * Real.posLog y) := hL_le
      _ = (3 : ℝ) ^ (r + 1) * (y * Real.posLog y ^ (r + 1)) := h3pow
      _ ≤ 3 ^ (r + 1) * (Real.exp 1 + y * Real.posLog y ^ (r + 1)) := hRHS_ge

/-- The bound of `mul_posLog_halflt_le`, for a finite `y` in `[0, ∞]`. -/
private theorem mul_posLog_halflt_le_ennreal {r : ℝ} (hr : 0 ≤ r) {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    y * ENNReal.ofReal ((1 + Real.posLog (2 * y.toReal)) ^ r * Real.posLog (2 * y.toReal)) ≤
      ENNReal.ofReal (3 ^ (r + 1)) *
        (ENNReal.ofReal (Real.exp 1) + ENNReal.mulLogPow (r + 1) y) := by
  let a : ℝ := y.toReal
  have hya : ENNReal.ofReal a = y := ENNReal.ofReal_toReal hy
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  have hreal := mul_posLog_halflt_le (r := r) hr ha_nonneg
  have hleft : y * ENNReal.ofReal ((1 + Real.posLog (2 * y.toReal)) ^ r * Real.posLog (2 * y.toReal)) =
      ENNReal.ofReal (a * ((1 + Real.posLog (2 * a)) ^ r * Real.posLog (2 * a))) := by
    rw [← hya]
    simp_rw [ENNReal.toReal_ofReal ha_nonneg]
    rw [ENNReal.ofReal_mul ha_nonneg]
  have hright : ENNReal.ofReal (3 ^ (r + 1)) *
        (ENNReal.ofReal (Real.exp 1) + ENNReal.mulLogPow (r + 1) y) =
      ENNReal.ofReal (3 ^ (r + 1) * (Real.exp 1 + a * Real.posLog a ^ (r + 1))) := by
    have h3_nonneg : 0 ≤ (3 : ℝ) ^ (r + 1) := Real.rpow_nonneg (by norm_num) (r + 1)
    have hexp_nonneg : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hterm_nonneg : 0 ≤ a * Real.posLog a ^ (r + 1) := by
      have hpow : 0 ≤ Real.posLog a ^ (r + 1) :=
        Real.rpow_nonneg Real.posLog_nonneg (r + 1)
      positivity
    rw [← hya, mulLogPow_ofReal (by linarith : 0 ≤ r + 1) ha_nonneg]
    rw [← ENNReal.ofReal_add hexp_nonneg hterm_nonneg]
    rw [← ENNReal.ofReal_mul h3_nonneg]
  rw [hleft, hright]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    a * ((1 + Real.posLog (2 * a)) ^ r * Real.posLog (2 * a))
        = a * (1 + Real.posLog (2 * a)) ^ r * Real.posLog (2 * a) := by ring
    _ ≤ 3 ^ (r + 1) * (Real.exp 1 + a * Real.posLog a ^ (r + 1)) := hreal

/-! ### The constant -/

/-- A nonnegative constant depending only on `r`, used in `lintegral_mulLogPow_le_of_tail`. -/
noncomputable def maximalMulLogPowConstant (r : ℝ) : ℝ≥0 :=
  Real.toNNReal (2 + 4 * 3 ^ (r + 1) * Real.exp 1)

private theorem maximalMulLogPowConstant_coe (r : ℝ) :
    (maximalMulLogPowConstant r : ℝ) = 2 + 4 * 3 ^ (r + 1) * Real.exp 1 := by
  unfold maximalMulLogPowConstant
  apply Real.coe_toNNReal
  positivity

/-- The constant `maximalMulLogPowConstant r` is positive. -/
theorem maximalMulLogPowConstant_pos (r : ℝ) : 0 < maximalMulLogPowConstant r := by
  apply NNReal.coe_pos.mp
  rw [maximalMulLogPowConstant_coe]
  have h := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (r + 1)
  have he := Real.exp_pos 1
  positivity

private theorem four_three_le_maximalMulLogPowConstant (r : ℝ) :
    ENNReal.ofReal (4 * 3 ^ (r + 1)) ≤ (maximalMulLogPowConstant r : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, maximalMulLogPowConstant_coe]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (r + 1)
  nlinarith [Real.exp_one_gt_d9]

private theorem two_add_four_three_exp_eq_maximalMulLogPowConstant (r : ℝ) :
    (2 : ℝ≥0∞) + ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1) =
      (maximalMulLogPowConstant r : ℝ≥0∞) := by
  have h3 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (r + 1)
  have he := Real.exp_pos 1
  have hP_nonneg : 0 ≤ 4 * 3 ^ (r + 1) * Real.exp 1 := by positivity
  calc
    (2 : ℝ≥0∞) + ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1)
        = ENNReal.ofReal (2 + 4 * 3 ^ (r + 1) * Real.exp 1) := by
            rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_add (by norm_num) hP_nonneg]
    _ = (maximalMulLogPowConstant r : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_coe_nnreal, maximalMulLogPowConstant_coe]

/-! ### The inequality -/

/-- Integration of a tail estimate, in `L log^r L`: if `s P{X > 2s} ≤ ∫_{Y > s} Y` for every
`s ≥ 0`, then `∫ X (log₊ X)^r ≤ C_r (1 + ∫ Y (log₊ Y)^{r+1})` for every `r ≥ 0`, with a constant
depending only on `r`. -/
theorem lintegral_mulLogPow_le_of_tail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hH : ∀ r : ℝ≥0, (r : ℝ≥0∞) * P {ω | (2 * (r : ℝ≥0∞)) < X ω} ≤
      ∫⁻ ω in {ω | (r : ℝ≥0∞) < Y ω}, Y ω ∂P)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, ENNReal.mulLogPow r (X ω) ∂P ≤
      maximalMulLogPowConstant r * (1 + ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) := by
  by_cases hYint : (∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) = ⊤
  · have hCne : (maximalMulLogPowConstant r : ℝ≥0∞) ≠ 0 :=
      ne_of_gt (ENNReal.coe_pos.mpr (maximalMulLogPowConstant_pos r))
    have hmul : (maximalMulLogPowConstant r : ℝ≥0∞) *
        (1 + ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) = ⊤ := by
      rw [hYint, add_top, ENNReal.mul_top hCne]
    rw [hmul]
    exact le_top
  have hYint_ne : (∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) ≠ ⊤ := hYint
  have hY_lt : ∀ᵐ ω ∂P, ENNReal.mulLogPow (r + 1) (Y ω) < ⊤ := by
    refine ae_lt_top' ?_ hYint_ne
    exact (measurable_mulLogPow (r + 1)).comp_aemeasurable hY
  have hY_ae_fin : ∀ᵐ ω ∂P, Y ω ≠ ⊤ := by
    filter_upwards [hY_lt] with ω hω htop
    rw [htop, mulLogPow_top (by linarith : 0 ≤ r + 1)] at hω
    exact (lt_irrefl ⊤) hω
  let ν : Measure ℝ := volume.restrict (Set.Ioi (1 : ℝ))
  let F2 : Ω × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((1 + Real.log z.2) ^ r) *
      ({z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1}.indicator (fun _ => (1 : ℝ≥0∞)) z)
  have hLogPowF : Measurable (fun z : Ω × ℝ => ENNReal.ofReal ((1 + Real.log z.2) ^ r)) := by
    have hm : Measurable (fun t : ℝ => (1 + Real.log t) ^ r) :=
      ((measurable_const (a := (1 : ℝ))).add Real.measurable_log).pow_const r
    exact ENNReal.measurable_ofReal.comp (hm.comp measurable_snd)
  have hSetF : NullMeasurableSet {z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1} (P.prod volume) :=
    nullMeasurableSet_lt ((ENNReal.measurable_ofReal.comp measurable_snd).aemeasurable) hX.comp_fst
  have hIndF : AEMeasurable
      (fun z : Ω × ℝ => ({z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1}.indicator
        (fun _ => (1 : ℝ≥0∞)) z)) (P.prod volume) :=
    aemeasurable_const.indicator₀ hSetF
  have hF2_aemeas : AEMeasurable F2 (P.prod volume) := hLogPowF.aemeasurable.mul hIndF
  have hF2_res : AEMeasurable F2 (P.prod ν) := by
    refine hF2_aemeas.mono_measure ?_
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hF2_cur : AEMeasurable (Function.uncurry fun ω t => F2 (ω, t)) (P.prod ν) := by
    have hfun : Function.uncurry (fun ω t => F2 (ω, t)) = F2 := by
      funext z
      rfl
    rw [hfun]
    exact hF2_res
  have hInner_ae : AEMeasurable (fun ω => ∫⁻ t, F2 (ω, t) ∂ν) P :=
    hF2_res.lintegral_prod_right'
  have hstep1 : ∫⁻ ω, ENNReal.mulLogPow r (X ω) ∂P ≤
      2 + 2 * ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P := by
    calc
      ∫⁻ ω, ENNReal.mulLogPow r (X ω) ∂P
          ≤ ∫⁻ ω, (2 + 2 * ∫⁻ t, F2 (ω, t) ∂ν) ∂P := by
              refine lintegral_mono fun ω => ?_
              exact mulLogPow_le_integral_indicator (X ω) hr
      _ = (∫⁻ ω, (2 : ℝ≥0∞) ∂P) +
            ∫⁻ ω, 2 * ∫⁻ t, F2 (ω, t) ∂ν ∂P := by
              rw [lintegral_add_left measurable_const]
      _ = 2 + 2 * ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P := by
              have hconst : (∫⁻ ω, (2 : ℝ≥0∞) ∂P) = 2 := by
                rw [lintegral_const, measure_univ, mul_one]
              rw [hconst, lintegral_const_mul'' _ hInner_ae]
  have hInner_eq : ∀ t : ℝ, ∫⁻ ω, F2 (ω, t) ∂P =
      ENNReal.ofReal ((1 + Real.log t) ^ r) * P {ω | ENNReal.ofReal t < X ω} := by
    intro t
    let S : Set Ω := {ω | ENNReal.ofReal t < X ω}
    have hS : NullMeasurableSet S P := nullMeasurableSet_lt aemeasurable_const hX
    have hInd : AEMeasurable (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) ω) P :=
      aemeasurable_const.indicator₀ hS
    calc
      ∫⁻ ω, F2 (ω, t) ∂P
          = ∫⁻ ω, ENNReal.ofReal ((1 + Real.log t) ^ r) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
              refine lintegral_congr fun ω => ?_
              by_cases h : ENNReal.ofReal t < X ω
              · have hmem : (ω, t) ∈ {z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1} := h
                have hS' : ω ∈ S := h
                dsimp only [F2]
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hS']
              · have hmem : (ω, t) ∉ {z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1} := h
                have hS' : ω ∉ S := h
                dsimp only [F2]
                rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hS']
      _ = ENNReal.ofReal ((1 + Real.log t) ^ r) *
            ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
              lintegral_const_mul'' _ hInd
      _ = ENNReal.ofReal ((1 + Real.log t) ^ r) * P S := by
              congr 1
              rw [lintegral_indicator₀ hS (fun _ => (1 : ℝ≥0∞)), setLIntegral_one]
  have hTail : ∀ t : ℝ, 1 < t →
      ENNReal.ofReal ((1 + Real.log t) ^ r) * P {ω | ENNReal.ofReal t < X ω} ≤
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) := by
    intro t ht
    let rho : ℝ≥0 := Real.toNNReal (t / 2)
    have hrho_real : (rho : ℝ) = t / 2 := Real.coe_toNNReal (t / 2) (by positivity)
    have hrho_enn : (rho : ℝ≥0∞) = ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, hrho_real]
    have htwo_half : (2 : ℝ≥0∞) * ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have htwo_rho : (2 * (rho : ℝ≥0∞)) = ENNReal.ofReal t := by
      rw [hrho_enn, htwo_half]
    have hH' := hH rho
    rw [htwo_rho, hrho_enn] at hH'
    have hstep_t : ENNReal.ofReal t * P {ω | ENNReal.ofReal t < X ω} ≤
        2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P := by
      calc
        ENNReal.ofReal t * P {ω | ENNReal.ofReal t < X ω}
            = (2 * ENNReal.ofReal (t / 2)) * P {ω | ENNReal.ofReal t < X ω} := by
                rw [htwo_half]
        _ = 2 * (ENNReal.ofReal (t / 2) * P {ω | ENNReal.ofReal t < X ω}) := by ring
        _ ≤ 2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P := by
            gcongr
    have hbase_nonneg : 0 ≤ 1 + Real.log t := by
      have := Real.log_pos ht
      linarith
    have hT_nonneg : 0 ≤ ((1 + Real.log t) ^ r) / t := by
      have hpow : 0 ≤ (1 + Real.log t) ^ r := Real.rpow_nonneg hbase_nonneg r
      positivity
    have hAt : ENNReal.ofReal ((1 + Real.log t) ^ r) =
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) * ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul hT_nonneg]
      congr 1
      rw [div_mul_cancel₀ _ (by linarith : (t : ℝ) ≠ 0)]
    calc
      ENNReal.ofReal ((1 + Real.log t) ^ r) * P {ω | ENNReal.ofReal t < X ω}
          = (ENNReal.ofReal (((1 + Real.log t) ^ r) / t) * ENNReal.ofReal t) *
              P {ω | ENNReal.ofReal t < X ω} := by rw [hAt]
      _ = ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
            (ENNReal.ofReal t * P {ω | ENNReal.ofReal t < X ω}) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
            (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) := by gcongr
  have hswap1 : ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P =
      ∫⁻ t, ∫⁻ ω, F2 (ω, t) ∂P ∂ν :=
    lintegral_lintegral_swap hF2_cur
  let H2 : Ω × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (((1 + Real.log z.2) ^ r) / z.2) *
      ({z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1}.indicator (fun _ => (1 : ℝ≥0∞)) z) *
      Y z.1
  have hAfun : Measurable (fun z : Ω × ℝ =>
      ENNReal.ofReal (((1 + Real.log z.2) ^ r) / z.2)) := by
    have hm : Measurable (fun t : ℝ => ((1 + Real.log t) ^ r) / t) :=
      (((measurable_const (a := (1 : ℝ))).add Real.measurable_log).pow_const r).div measurable_id
    exact ENNReal.measurable_ofReal.comp (hm.comp measurable_snd)
  have hSetH : NullMeasurableSet {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} (P.prod volume) :=
    nullMeasurableSet_lt
      ((ENNReal.measurable_ofReal.comp (measurable_snd.div_const 2)).aemeasurable) hY.comp_fst
  have hIndH : AEMeasurable
      (fun z : Ω × ℝ => ({z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1}.indicator
        (fun _ => (1 : ℝ≥0∞)) z)) (P.prod volume) :=
    aemeasurable_const.indicator₀ hSetH
  have hH2_aemeas : AEMeasurable H2 (P.prod volume) :=
    (hAfun.aemeasurable.mul hIndH).mul hY.comp_fst
  have hH2_res : AEMeasurable H2 (P.prod ν) := by
    refine hH2_aemeas.mono_measure ?_
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hH2_cur : AEMeasurable (Function.uncurry fun ω t => H2 (ω, t)) (P.prod ν) := by
    have hfun : Function.uncurry (fun ω t => H2 (ω, t)) = H2 := by
      funext z
      rfl
    rw [hfun]
    exact hH2_res
  have hH2_inner_ae : AEMeasurable (fun t => ∫⁻ ω, H2 (ω, t) ∂P) ν :=
    hH2_res.lintegral_prod_left'
  have hInnerH_eq : ∀ t : ℝ,
      ∫⁻ ω, H2 (ω, t) ∂P =
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P := by
    intro t
    let S : Set Ω := {ω | ENNReal.ofReal (t / 2) < Y ω}
    have hS : NullMeasurableSet S P := nullMeasurableSet_lt aemeasurable_const hY
    have hIndY : AEMeasurable (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω) P :=
      (aemeasurable_const.indicator₀ hS).mul hY
    calc
      ∫⁻ ω, H2 (ω, t) ∂P
          = ∫⁻ ω, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω) ∂P := by
              refine lintegral_congr fun ω => ?_
              by_cases h : ENNReal.ofReal (t / 2) < Y ω
              · have hmem : (ω, t) ∈
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS' : ω ∈ S := h
                dsimp only [H2]
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hS']
                simp
              · have hmem : (ω, t) ∉
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS' : ω ∉ S := h
                dsimp only [H2]
                rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hS']
                simp
      _ = ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
            ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω ∂P :=
              lintegral_const_mul'' _ hIndY
      _ = ENNReal.ofReal (((1 + Real.log t) ^ r) / t) * ∫⁻ ω in S, Y ω ∂P := by
              congr 1
              have hcongr : (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω) =
                  S.indicator (fun ω => Y ω) := by
                funext ω
                by_cases h : ω ∈ S <;> simp [h]
              rw [hcongr, lintegral_indicator₀ hS (fun ω => Y ω)]
  have hInnerY_ae : AEMeasurable (fun t : ℝ =>
      ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
        ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ν :=
    hH2_inner_ae.congr (Eventually.of_forall fun t => hInnerH_eq t)
  have hstep2 : ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P ≤
      2 * ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
        (∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := by
    rw [hswap1]
    have hmono : ∫⁻ t, ∫⁻ ω, F2 (ω, t) ∂P ∂ν ≤
        ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := by
      refine lintegral_mono_ae ?_
      have hν_pos : ∀ᵐ t ∂ν, 1 < t := by
        simpa [ν, Set.mem_Ioi] using
          ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi
      filter_upwards [hν_pos] with t ht
      rw [hInner_eq t]
      exact hTail t ht
    have hfactor : ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν =
        ∫⁻ t, 2 * (ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := by
      refine lintegral_congr fun t => ?_
      ring
    have hpull : ∫⁻ t, 2 * (ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν =
        2 * ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P ∂ν :=
      lintegral_const_mul'' (2 : ℝ≥0∞) hInnerY_ae
    calc
      ∫⁻ t, ∫⁻ ω, F2 (ω, t) ∂P ∂ν
          ≤ ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
              (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := hmono
      _ = ∫⁻ t, 2 * (ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
              ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := hfactor
      _ = 2 * ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
              ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P ∂ν := hpull
  have hswap2 : ∫⁻ t, ∫⁻ ω, H2 (ω, t) ∂P ∂ν =
      ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P :=
    (lintegral_lintegral_swap hH2_cur).symm
  have hInnerA : ∀ ω, Y ω ≠ ⊤ →
      ∫⁻ t, H2 (ω, t) ∂ν ≤
        Y ω * ENNReal.ofReal ((1 + Real.posLog (2 * (Y ω).toReal)) ^ r *
          Real.posLog (2 * (Y ω).toReal)) := by
    intro ω hy
    let S : Set ℝ := {t : ℝ | ENNReal.ofReal (t / 2) < Y ω}
    have hSmeas : MeasurableSet S := by
      exact measurableSet_lt
        (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const
    have hf_meas : Measurable (fun t : ℝ =>
        ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
          (S.indicator (fun _ => (1 : ℝ≥0∞)) t)) := by
      have hm : Measurable (fun t : ℝ => ((1 + Real.log t) ^ r) / t) :=
        (((measurable_const (a := (1 : ℝ))).add Real.measurable_log).pow_const r).div measurable_id
      exact (ENNReal.measurable_ofReal.comp hm).mul (measurable_const.indicator hSmeas)
    calc
      ∫⁻ t, H2 (ω, t) ∂ν
          = ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) t) * Y ω ∂ν := by
              refine lintegral_congr fun t => ?_
              by_cases h : ENNReal.ofReal (t / 2) < Y ω
              · have hmem : (ω, t) ∈
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS' : t ∈ S := h
                dsimp only [H2]
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hS']
              · have hmem : (ω, t) ∉
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS' : t ∉ S := h
                dsimp only [H2]
                rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hS']
      _ = Y ω * ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂ν := by
              have h := lintegral_mul_const'' (μ := ν) (Y ω) hf_meas.aemeasurable
              rw [h, mul_comm]
      _ ≤ Y ω * ENNReal.ofReal ((1 + Real.posLog (2 * (Y ω).toReal)) ^ r *
              Real.posLog (2 * (Y ω).toReal)) := by
              gcongr
              change ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
                ({t : ℝ | ENNReal.ofReal (t / 2) < Y ω}.indicator
                  (fun _ => (1 : ℝ≥0∞)) t) ∂volume ≤ _
              exact lintegral_log_indicator_halflt_le r hr hy
  have hH2_t_eq : ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
        (∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν =
      ∫⁻ t, ∫⁻ ω, H2 (ω, t) ∂P ∂ν := by
    refine lintegral_congr fun t => ?_
    exact (hInnerH_eq t).symm
  have hInner_bound : (fun ω => ∫⁻ t, H2 (ω, t) ∂ν) ≤ᵐ[P] fun ω =>
      ENNReal.ofReal (3 ^ (r + 1)) *
        (ENNReal.ofReal (Real.exp 1) + ENNReal.mulLogPow (r + 1) (Y ω)) := by
    filter_upwards [hY_ae_fin] with ω hy
    exact (hInnerA ω hy).trans (mul_posLog_halflt_le_ennreal hr hy)
  have hsum_ae : AEMeasurable (fun ω =>
      ENNReal.ofReal (Real.exp 1) + ENNReal.mulLogPow (r + 1) (Y ω)) P :=
    aemeasurable_const.add ((measurable_mulLogPow (r + 1)).comp_aemeasurable hY)
  have hfinal_inner : ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P ≤
      ENNReal.ofReal (3 ^ (r + 1)) *
        (ENNReal.ofReal (Real.exp 1) +
          ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) := by
    calc
      ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (3 ^ (r + 1)) *
              (ENNReal.ofReal (Real.exp 1) + ENNReal.mulLogPow (r + 1) (Y ω)) ∂P :=
              lintegral_mono_ae hInner_bound
      _ = ENNReal.ofReal (3 ^ (r + 1)) *
            ∫⁻ ω, (ENNReal.ofReal (Real.exp 1) +
              ENNReal.mulLogPow (r + 1) (Y ω)) ∂P :=
              lintegral_const_mul'' _ hsum_ae
      _ = ENNReal.ofReal (3 ^ (r + 1)) *
            ((∫⁻ ω, ENNReal.ofReal (Real.exp 1) ∂P) +
              ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) := by
              congr 1
              exact lintegral_add_left measurable_const _
      _ = ENNReal.ofReal (3 ^ (r + 1)) *
            (ENNReal.ofReal (Real.exp 1) +
              ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) := by
              have hconst : (∫⁻ ω, ENNReal.ofReal (Real.exp 1) ∂P) =
                  ENNReal.ofReal (Real.exp 1) := by
                rw [lintegral_const, measure_univ, mul_one]
              rw [hconst]
  have hTotal : ∫⁻ ω, ENNReal.mulLogPow r (X ω) ∂P ≤
      2 + 4 * (ENNReal.ofReal (3 ^ (r + 1)) *
        (ENNReal.ofReal (Real.exp 1) +
          ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P)) := by
    calc
      ∫⁻ ω, ENNReal.mulLogPow r (X ω) ∂P
          ≤ 2 + 2 * ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P := hstep1
      _ ≤ 2 + 2 * (2 * ∫⁻ t, ENNReal.ofReal (((1 + Real.log t) ^ r) / t) *
            (∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν) := by gcongr
      _ = 2 + 2 * (2 * ∫⁻ t, ∫⁻ ω, H2 (ω, t) ∂P ∂ν) := by rw [hH2_t_eq]
      _ = 2 + 4 * ∫⁻ t, ∫⁻ ω, H2 (ω, t) ∂P ∂ν := by ring
      _ = 2 + 4 * ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P := by rw [hswap2]
      _ ≤ 2 + 4 * (ENNReal.ofReal (3 ^ (r + 1)) *
            (ENNReal.ofReal (Real.exp 1) +
              ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P)) := by gcongr
  have hArith : 4 * (ENNReal.ofReal (3 ^ (r + 1)) *
        (ENNReal.ofReal (Real.exp 1) +
          ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P)) =
      ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1) +
        ENNReal.ofReal (4 * 3 ^ (r + 1)) *
          ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P := by
    have h3pos : 0 < (3 : ℝ) ^ (r + 1) :=
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (r + 1)
    have h43_nonneg : 0 ≤ 4 * (3 : ℝ) ^ (r + 1) := by positivity
    have h4A : (4 : ℝ≥0∞) * ENNReal.ofReal (3 ^ (r + 1)) =
        ENNReal.ofReal (4 * 3 ^ (r + 1)) := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      4 * (ENNReal.ofReal (3 ^ (r + 1)) *
          (ENNReal.ofReal (Real.exp 1) + ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P))
          = (4 * ENNReal.ofReal (3 ^ (r + 1))) *
              (ENNReal.ofReal (Real.exp 1) +
                ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) := by rw [← mul_assoc]
      _ = (4 * ENNReal.ofReal (3 ^ (r + 1))) * ENNReal.ofReal (Real.exp 1) +
            (4 * ENNReal.ofReal (3 ^ (r + 1))) *
              ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P := by rw [mul_add]
      _ = ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1) +
            ENNReal.ofReal (4 * 3 ^ (r + 1)) *
              ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P := by
          rw [h4A]
          congr 1
          rw [← ENNReal.ofReal_mul h43_nonneg]
  have hfinal : 2 + 4 * (ENNReal.ofReal (3 ^ (r + 1)) *
        (ENNReal.ofReal (Real.exp 1) +
          ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P)) ≤
      maximalMulLogPowConstant r *
        (1 + ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P) := by
    let I : ℝ≥0∞ := ∫⁻ ω, ENNReal.mulLogPow (r + 1) (Y ω) ∂P
    let C : ℝ≥0∞ := (maximalMulLogPowConstant r : ℝ≥0∞)
    have htwo : (2 : ℝ≥0∞) + ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1) = C :=
      two_add_four_three_exp_eq_maximalMulLogPowConstant r
    have hQ : ENNReal.ofReal (4 * 3 ^ (r + 1)) ≤ C :=
      four_three_le_maximalMulLogPowConstant r
    have h1 : (2 : ℝ≥0∞) + ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1) ≤ C :=
      le_of_eq htwo
    have h2 : ENNReal.ofReal (4 * 3 ^ (r + 1)) * I ≤ C * I :=
      mul_le_mul' hQ le_rfl
    calc
      2 + 4 * (ENNReal.ofReal (3 ^ (r + 1)) *
          (ENNReal.ofReal (Real.exp 1) + I))
          = 2 + (ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1) +
              ENNReal.ofReal (4 * 3 ^ (r + 1)) * I) := by rw [hArith]
      _ = ((2 : ℝ≥0∞) + ENNReal.ofReal (4 * 3 ^ (r + 1) * Real.exp 1)) +
            ENNReal.ofReal (4 * 3 ^ (r + 1)) * I := by rw [add_assoc]
      _ ≤ C + C * I := add_le_add h1 h2
      _ = C * (1 + I) := by rw [mul_add, mul_one]
  exact hTotal.trans hfinal

end Kallenberg.Internal.ErgodicTheory
