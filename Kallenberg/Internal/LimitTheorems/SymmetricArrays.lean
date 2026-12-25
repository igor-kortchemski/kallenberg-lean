/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Sequences

/-! # Auxiliary results ([kallenberg2021], 6.6, 6.12)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.NullArrays`.

The arrays are triangular arrays `ξ n j` of real random variables with finite rows `ι n`,
measurable, independent within each row, and null in the sense `sup_j E(|ξ n j| ∧ 1) → 0`. The main
tools are:

* products and sums: `∏_j (1 - a n j) → exp (-s)` iff `∑_j a n j → s` when `sup_j a n j → 0`;
* a squeeze: if `|D n - a B n| ≤ η (B n + 1)` eventually for every `η > 0`, then `D n → a b` iff
  `B n → b`;
* Laplace transforms of the row sums of squares and characteristic functions of the row sums of
  symmetric terms. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace Kallenberg.Internal.LimitTheorems.SymmetricArray

/-! ### Products and sums of small nonnegative numbers -/

/-- For `0 ≤ a ≤ δ ≤ 1/2`, `exp (-(1 + 2δ) a) ≤ 1 - a`. -/
lemma exp_neg_mul_le_one_sub {a δ : ℝ} (ha : 0 ≤ a) (haδ : a ≤ δ) (hδ : δ ≤ 1 / 2) :
    Real.exp (-((1 + 2 * δ) * a)) ≤ 1 - a := by
  have h1 := Real.add_one_le_exp ((1 + 2 * δ) * a)
  have h2 : 1 ≤ ((1 + 2 * δ) * a + 1) * (1 - a) := by
    nlinarith [mul_le_mul_of_nonneg_left haδ ha]
  have h3 : 1 ≤ Real.exp ((1 + 2 * δ) * a) * (1 - a) :=
    h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
  calc Real.exp (-((1 + 2 * δ) * a)) = Real.exp (-((1 + 2 * δ) * a)) * 1 := by ring
    _ ≤ Real.exp (-((1 + 2 * δ) * a)) * (Real.exp ((1 + 2 * δ) * a) * (1 - a)) :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 1 - a := by rw [← mul_assoc, ← Real.exp_add]; simp

/-- `∏ (1 - a j) ≤ exp (-∑ a j)` for numbers `a j ∈ [0, 1]`. -/
lemma prod_one_sub_le_exp_neg_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h1 : ∀ j ∈ s, a j ≤ 1) :
    ∏ j ∈ s, (1 - a j) ≤ Real.exp (-∑ j ∈ s, a j) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j hj
    linarith [h1 j hj]
  · intro j _
    linarith [Real.add_one_le_exp (-a j)]

/-- `exp (-(1 + 2δ) ∑ a j) ≤ ∏ (1 - a j)` for numbers `a j ∈ [0, δ]`, `δ ≤ 1/2`. -/
lemma exp_neg_mul_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ) {δ : ℝ}
    (h0 : ∀ j ∈ s, 0 ≤ a j) (hδ' : ∀ j ∈ s, a j ≤ δ) (hδ : δ ≤ 1 / 2) :
    Real.exp (-((1 + 2 * δ) * ∑ j ∈ s, a j)) ≤ ∏ j ∈ s, (1 - a j) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le)
    fun j hj ↦ exp_neg_mul_le_one_sub (h0 j hj) (hδ' j hj) hδ

/-- Products and sums of a null array of nonnegative numbers with finite rows (real form of
[kallenberg2021], Lemma 6.8): `∏_j (1 - a n j) → exp (-s)` iff `∑_j a n j → s`. -/
theorem tendsto_prod_one_sub_iff_tendsto_sum {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (a : (n : ℕ) → ι n → ℝ) (h0 : ∀ n j, 0 ≤ a n j)
    (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, a n j ≤ δ) (s : ℝ) :
    Tendsto (fun n ↦ ∏ j, (1 - a n j)) atTop (𝓝 (Real.exp (-s))) ↔
      Tendsto (fun n ↦ ∑ j, a n j) atTop (𝓝 s) := by
  set d : ℕ → ℝ := fun n ↦ ⨆ j, a n j with hd_def
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦ Real.iSup_nonneg (h0 n)
  have hle : ∀ n j, a n j ≤ d n := fun n j ↦ le_ciSup (Finite.bddAbove_range _) j
  have hd : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsmall (ε / 2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 n)]
    exact (Real.iSup_le hn (by positivity)).trans_lt (by linarith)
  have hev : ∀ᶠ n in atTop, d n ≤ 1 / 2 := hd.eventually (ge_mem_nhds (by norm_num))
  have hupper : ∀ n, d n ≤ 1 → ∏ j, (1 - a n j) ≤ Real.exp (-∑ j, a n j) := fun n hn ↦
    prod_one_sub_le_exp_neg_sum _ _ (fun j _ ↦ (hle n j).trans hn)
  have hlower : ∀ n, d n ≤ 1 / 2 →
      Real.exp (-((1 + 2 * d n) * ∑ j, a n j)) ≤ ∏ j, (1 - a n j) := fun n hn ↦
    exp_neg_mul_sum_le_prod_one_sub _ _ (fun j _ ↦ h0 n j) (fun j _ ↦ hle n j) hn
  have hcoef : Tendsto (fun n ↦ 1 + 2 * d n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hd.const_mul 2)
  constructor
  · intro hP
    have hpos : ∀ᶠ n in atTop, 0 < ∏ j, (1 - a n j) :=
      hP.eventually (lt_mem_nhds (Real.exp_pos _))
    have hL : Tendsto (fun n ↦ -Real.log (∏ j, (1 - a n j))) atTop (𝓝 s) := by
      have := ((Real.continuousAt_log (Real.exp_pos (-s)).ne').tendsto.comp hP).neg
      simpa [Function.comp_def, Real.log_exp] using this
    have hlow : Tendsto (fun n ↦ -Real.log (∏ j, (1 - a n j)) / (1 + 2 * d n)) atTop (𝓝 s) := by
      have := hL.div hcoef one_ne_zero
      rw [div_one] at this
      exact this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hL ?_ ?_
    · filter_upwards [hpos, hev] with n hn hdn
      rw [div_le_iff₀ (by linarith [hd0 n])]
      have := Real.log_le_log (Real.exp_pos _) (hlower n hdn)
      rw [Real.log_exp] at this
      linarith
    · filter_upwards [hpos, hev] with n hn hdn
      have := Real.log_le_log hn (hupper n (by linarith))
      rw [Real.log_exp] at this
      linarith
  · intro hA
    have h1 : Tendsto (fun n ↦ Real.exp (-((1 + 2 * d n) * ∑ j, a n j))) atTop
        (𝓝 (Real.exp (-s))) := by
      have := (Real.continuous_exp.tendsto _).comp (hcoef.mul hA).neg
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun n ↦ Real.exp (-∑ j, a n j)) atTop (𝓝 (Real.exp (-s))) :=
      (Real.continuous_exp.tendsto _).comp hA.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hev] with n hdn using hlower n hdn
    · filter_upwards [hev] with n hdn using hupper n (by linarith)

/-- Upper bound for sums by products: if `∏_j (1 - a j) ≥ κ > 0` with `a j ∈ [0, 1]`, then
`∑_j a j ≤ -log κ`. -/
lemma sum_le_neg_log_of_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h1 : ∀ j ∈ s, a j ≤ 1) {κ : ℝ} (hκ : 0 < κ)
    (h : κ ≤ ∏ j ∈ s, (1 - a j)) : ∑ j ∈ s, a j ≤ -Real.log κ := by
  have := Real.log_le_log hκ (h.trans (prod_one_sub_le_exp_neg_sum s a h1))
  rw [Real.log_exp] at this
  linarith

/-! ### A squeeze for approximately proportional sequences -/

/-- If `|D n - a B n| ≤ η (B n + 1)` eventually for every `η > 0`, with `a > 0` and `B ≥ 0`, then
`D n → a b` iff `B n → b`. -/
theorem tendsto_iff_of_approx {D B : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hB : ∀ n, 0 ≤ B n)
    (happrox : ∀ η > 0, ∀ᶠ n in atTop, |D n - a * B n| ≤ η * (B n + 1)) (b : ℝ) :
    Tendsto D atTop (𝓝 (a * b)) ↔ Tendsto B atTop (𝓝 b) := by
  constructor
  · intro hD
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ n in atTop, B n ≤ K := by
      refine ⟨2 * (a * b + 1) / a + 1, ?_⟩
      filter_upwards [happrox (a / 2) (by positivity),
        hD.eventually (gt_mem_nhds (lt_add_one (a * b)))] with n h1 h2
      rw [abs_le] at h1
      have h3 : a * B n ≤ 2 * (a * b + 1) + a := by linarith [h1.1]
      rw [div_add_one ha.ne', le_div_iff₀ ha]
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK1 : 0 < |K| + 1 := by positivity
    filter_upwards [hK, happrox (a * ε / (2 * (|K| + 1))) (by positivity),
      Metric.tendsto_nhds.mp hD (a * ε / 2) (by positivity)] with n hn h1 h2
    rw [Real.dist_eq] at h2 ⊢
    have hB1 : B n + 1 ≤ |K| + 1 := by linarith [le_abs_self K]
    have e1 : a * ε / (2 * (|K| + 1)) * (B n + 1) ≤ a * ε / 2 := by
      calc a * ε / (2 * (|K| + 1)) * (B n + 1) ≤ a * ε / (2 * (|K| + 1)) * (|K| + 1) := by
            gcongr
        _ = a * ε / 2 := by field_simp
    have e2 : |a * B n - a * b| ≤ |D n - a * B n| + |D n - a * b| := by
      calc |a * B n - a * b| = |(D n - a * b) - (D n - a * B n)| := by congr 1; ring
        _ ≤ |D n - a * b| + |D n - a * B n| := abs_sub _ _
        _ = _ := add_comm _ _
    have e3 : a * |B n - b| < a * ε := by
      rw [← abs_of_pos ha, ← abs_mul, mul_sub, abs_of_pos ha]
      linarith
    exact lt_of_mul_lt_mul_left e3 ha.le
  · intro hBt
    have hb : 0 ≤ b := ge_of_tendsto' hBt hB
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [happrox (ε / (2 * (b + 2))) (by positivity),
      Metric.tendsto_nhds.mp hBt (min 1 (ε / (2 * a))) (by positivity)] with n h1 h2
    rw [Real.dist_eq] at h2 ⊢
    have hB1 : B n + 1 ≤ b + 2 := by
      have := (abs_lt.mp (h2.trans_le (min_le_left _ _))).2
      linarith
    have e1 : ε / (2 * (b + 2)) * (B n + 1) ≤ ε / 2 := by
      calc ε / (2 * (b + 2)) * (B n + 1) ≤ ε / (2 * (b + 2)) * (b + 2) := by gcongr
        _ = ε / 2 := by field_simp
    have e2 : a * |B n - b| < ε / 2 := by
      have := h2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    calc |D n - a * b| ≤ |D n - a * B n| + |a * B n - a * b| := abs_sub_le _ _ _
      _ = |D n - a * B n| + a * |B n - b| := by rw [← mul_sub, abs_mul, abs_of_pos ha]
      _ < ε := by linarith

/-- Under the hypothesis of `tendsto_iff_of_approx`, an eventual upper bound on `D` gives an
eventual upper bound on `B`. -/
theorem eventually_le_of_approx {D B : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (happrox : ∀ η > 0, ∀ᶠ n in atTop, |D n - a * B n| ≤ η * (B n + 1)) {K : ℝ}
    (hD : ∀ᶠ n in atTop, D n ≤ K) : ∀ᶠ n in atTop, B n ≤ (2 * K + a) / a := by
  filter_upwards [happrox (a / 2) (by positivity), hD] with n h1 h2
  rw [abs_le] at h1
  rw [le_div_iff₀ ha]
  linarith [h1.1]

/-! ### Pointwise estimates -/

/-- Second-order estimate for `1 - cos (t x)` against `(t² / 2) (x² ∧ 1)`. -/
lemma abs_one_sub_cos_sub_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (htε : |t| * ε ≤ 1)
    (x : ℝ) :
    |(1 - Real.cos (t * x)) - t ^ 2 / 2 * min (x ^ 2) 1| ≤
      t ^ 4 * ε * min (x ^ 2) 1 + (if ε < |x| then 2 + t ^ 2 / 2 else 0) := by
  by_cases hx : ε < |x|
  · simp only [hx, ↓reduceIte]
    have hm0 : 0 ≤ min (x ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    have hm1 : min (x ^ 2) 1 ≤ 1 := min_le_right _ _
    have hc1 := Real.cos_le_one (t * x)
    have hc2 := Real.neg_one_le_cos (t * x)
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have h4 : 0 ≤ t ^ 4 * ε * min (x ^ 2) 1 := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  · simp only [hx, ↓reduceIte, add_zero]
    replace hx := not_lt.mp hx
    have hx2 : x ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hx21 : x ^ 2 ≤ 1 := hx2.trans (by nlinarith)
    rw [min_eq_left hx21]
    have htx : |t * x| ≤ 1 := by
      rw [abs_mul]
      calc |t| * |x| ≤ |t| * ε := by gcongr
        _ ≤ 1 := htε
    have hb := Real.cos_bound htx
    have e : |(1 - Real.cos (t * x)) - t ^ 2 / 2 * x ^ 2| =
        |Real.cos (t * x) - (1 - (t * x) ^ 2 / 2)| := by
      rw [← abs_neg]; congr 1; ring
    rw [e]
    refine hb.trans ?_
    have h1 : |t * x| ^ 4 = t ^ 4 * x ^ 2 * x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    rw [h1]
    have hxx : x ^ 2 ≤ ε := hx2.trans (by nlinarith)
    have ht4 : 0 ≤ t ^ 4 := by positivity
    have : t ^ 4 * x ^ 2 * x ^ 2 ≤ t ^ 4 * ε * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hxx (mul_nonneg ht4 (sq_nonneg x))
      nlinarith
    nlinarith [sq_nonneg x]

/-- First-order estimate for `1 - exp (-t x²)` against `t (x² ∧ 1)`, for `t ≥ 0`. -/
lemma abs_one_sub_exp_sub_le {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (htε : t * ε ≤ 1) (x : ℝ) :
    |(1 - Real.exp (-(t * x ^ 2))) - t * min (x ^ 2) 1| ≤
      t ^ 2 * ε * min (x ^ 2) 1 + (if ε < |x| then 1 + t else 0) := by
  by_cases hx : ε < |x|
  · simp only [hx, ↓reduceIte]
    have hm0 : 0 ≤ min (x ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    have hm1 : min (x ^ 2) 1 ≤ 1 := min_le_right _ _
    have he1 : Real.exp (-(t * x ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have he0 := Real.exp_pos (-(t * x ^ 2))
    have h4 : 0 ≤ t ^ 2 * ε * min (x ^ 2) 1 := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  · simp only [hx, ↓reduceIte, add_zero]
    replace hx := not_lt.mp hx
    have hx2 : x ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hx21 : x ^ 2 ≤ 1 := hx2.trans (by nlinarith)
    rw [min_eq_left hx21]
    have hxx : x ^ 2 ≤ ε := hx2.trans (by nlinarith)
    have hy0 : 0 ≤ t * x ^ 2 := mul_nonneg ht (sq_nonneg x)
    have hy1 : t * x ^ 2 ≤ 1 := by
      calc t * x ^ 2 ≤ t * ε := by gcongr
        _ ≤ 1 := htε
    have hb := Real.abs_exp_sub_one_sub_id_le (x := -(t * x ^ 2))
      (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
    have e : |(1 - Real.exp (-(t * x ^ 2))) - t * x ^ 2| =
        |Real.exp (-(t * x ^ 2)) - 1 - -(t * x ^ 2)| := by
      rw [← abs_neg]; congr 1; ring
    rw [e]
    refine hb.trans ?_
    have h1 : (-(t * x ^ 2)) ^ 2 = t ^ 2 * x ^ 2 * x ^ 2 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_left hxx (mul_nonneg (sq_nonneg t) (sq_nonneg x))
    nlinarith [sq_nonneg x, sq_nonneg t]

/-- `1 - cos (t x) ≤ (t² / 2 + 2) (|x| ∧ 1)`. -/
lemma one_sub_cos_le_mul_min_abs_one (t x : ℝ) :
    1 - Real.cos (t * x) ≤ (t ^ 2 / 2 + 2) * min |x| 1 := by
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := t * x)
  have hc2 := Real.neg_one_le_cos (t * x)
  by_cases hx : |x| ≤ 1
  · rw [min_eq_left hx]
    have hx2 : x ^ 2 ≤ |x| := by
      rw [← sq_abs]; nlinarith [abs_nonneg x]
    have : t ^ 2 * x ^ 2 ≤ t ^ 2 * |x| := mul_le_mul_of_nonneg_left hx2 (sq_nonneg t)
    nlinarith [abs_nonneg x, sq_nonneg t]
  · rw [min_eq_right (le_of_not_ge hx)]
    nlinarith [sq_nonneg t]

/-- `1 - exp (-(t x²)) ≤ (t + 1) (|x| ∧ 1)` for `t ≥ 0`. -/
lemma one_sub_exp_le_mul_min_abs_one {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    1 - Real.exp (-(t * x ^ 2)) ≤ (t + 1) * min |x| 1 := by
  have he := Real.add_one_le_exp (-(t * x ^ 2))
  have he0 := Real.exp_pos (-(t * x ^ 2))
  by_cases hx : |x| ≤ 1
  · rw [min_eq_left hx]
    have hx2 : x ^ 2 ≤ |x| := by
      rw [← sq_abs]; nlinarith [abs_nonneg x]
    have : t * x ^ 2 ≤ t * |x| := mul_le_mul_of_nonneg_left hx2 ht
    nlinarith [abs_nonneg x]
  · rw [min_eq_right (le_of_not_ge hx)]
    linarith

/-! ### Row sums of expectations -/

section Arrays

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded measurable function of a random variable is integrable. -/
lemma integrable_comp_of_abs_le {X : Ω → ℝ} (hX : Measurable X) {g : ℝ → ℝ} (hg : Measurable g)
    {K : ℝ} (hK : ∀ x, |g x| ≤ K) : Integrable (fun ω ↦ g (X ω)) P :=
  Integrable.of_bound (hg.comp hX).aestronglyMeasurable K (ae_of_all _ fun ω ↦ by
    simpa [Real.norm_eq_abs] using hK (X ω))

/-- `X² ∧ 1` is integrable. -/
lemma integrable_min_sq_one {X : Ω → ℝ} (hX : Measurable X) :
    Integrable (fun ω ↦ min (X ω ^ 2) 1) P :=
  integrable_comp_of_abs_le (g := fun x ↦ min (x ^ 2) 1) hX (by fun_prop) (K := 1) fun x ↦ by
    rw [abs_of_nonneg (le_min (sq_nonneg _) zero_le_one)]; exact min_le_right _ _

/-- Integrated form of a pointwise estimate `|g x - a (x² ∧ 1)| ≤ c (x² ∧ 1) + M 1{|x| > ε}`. -/
lemma abs_integral_sub_le_of_pointwise {X : Ω → ℝ} (hX : Measurable X) {g : ℝ → ℝ}
    (hg : Measurable g) {K a c ε M : ℝ} (hgK : ∀ x, |g x| ≤ K)
    (hpt : ∀ x, |g x - a * min (x ^ 2) 1| ≤ c * min (x ^ 2) 1 + (if ε < |x| then M else 0)) :
    |∫ ω, g (X ω) ∂P - a * ∫ ω, min (X ω ^ 2) 1 ∂P| ≤
      c * ∫ ω, min (X ω ^ 2) 1 ∂P + M * P.real {ω | ε < |X ω|} := by
  have hi1 := integrable_comp_of_abs_le (P := P) hX hg hgK
  have hi2 := integrable_min_sq_one (P := P) hX
  have hs : MeasurableSet {ω | ε < |X ω|} := measurableSet_lt measurable_const (by fun_prop)
  have hind : (fun ω ↦ if ε < |X ω| then M else 0) = {ω | ε < |X ω|}.indicator (fun _ ↦ M) := by
    funext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hi3 : Integrable (fun ω ↦ if ε < |X ω| then M else 0) P := by
    rw [hind]; exact (integrable_const M).indicator hs
  rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul a)]
  calc |∫ ω, (g (X ω) - a * min (X ω ^ 2) 1) ∂P|
      ≤ ∫ ω, |g (X ω) - a * min (X ω ^ 2) 1| ∂P := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ g (X ω) - a * min (X ω ^ 2) 1)
    _ ≤ ∫ ω, (c * min (X ω ^ 2) 1 + (if ε < |X ω| then M else 0)) ∂P :=
        integral_mono (hi1.sub (hi2.const_mul a)).abs ((hi2.const_mul c).add hi3)
          fun ω ↦ hpt (X ω)
    _ = c * ∫ ω, min (X ω ^ 2) 1 ∂P + M * P.real {ω | ε < |X ω|} := by
        rw [integral_add (hi2.const_mul c) hi3, integral_const_mul, hind,
          integral_indicator_const _ hs, smul_eq_mul, mul_comm (P.real _)]

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ}

/-- Row sums of expectations of `g (ξ n j)` are approximately proportional to the row sums
`∑_j E(ξ n j² ∧ 1)` when `∑_j P{|ξ n j| > ε} → 0` for every `ε > 0` and `g x` is close to
`a (x² ∧ 1)` near `0`. -/
theorem approx_of_pointwise (hξ : ∀ n j, Measurable (ξ n j))
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0))
    {g : ℝ → ℝ} (hg : Measurable g) {K a C M ε₀ : ℝ} (hgK : ∀ x, |g x| ≤ K) (hε₀ : 0 < ε₀)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hpt : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x,
      |g x - a * min (x ^ 2) 1| ≤ C * ε * min (x ^ 2) 1 + (if ε < |x| then M else 0)) :
    ∀ η > 0, ∀ᶠ n in atTop,
      |∑ j, ∫ ω, g (ξ n j ω) ∂P - a * ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P| ≤
        η * (∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P + 1) := by
  intro η hη
  set ε := min ε₀ (η / (C + 1)) with hε_def
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hCε : C * ε ≤ η := by
    calc C * ε ≤ C * (η / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
  filter_upwards [(hi ε hε).eventually (ge_mem_nhds (show (0 : ℝ) < η / (M + 1) by positivity))]
    with n hn
  have hB0 : 0 ≤ ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one
  have hT0 : 0 ≤ ∑ j, P.real {ω | ε < |ξ n j ω|} :=
    Finset.sum_nonneg fun j _ ↦ measureReal_nonneg
  have hMT : M * ∑ j, P.real {ω | ε < |ξ n j ω|} ≤ η := by
    calc M * _ ≤ M * (η / (M + 1)) := mul_le_mul_of_nonneg_left hn hM
      _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
  have hCB := mul_le_mul_of_nonneg_right hCε hB0
  calc |∑ j, ∫ ω, g (ξ n j ω) ∂P - a * ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P|
      = |∑ j, (∫ ω, g (ξ n j ω) ∂P - a * ∫ ω, min (ξ n j ω ^ 2) 1 ∂P)| := by
        rw [Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ j, |∫ ω, g (ξ n j ω) ∂P - a * ∫ ω, min (ξ n j ω ^ 2) 1 ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (C * ε * ∫ ω, min (ξ n j ω ^ 2) 1 ∂P + M * P.real {ω | ε < |ξ n j ω|}) :=
        Finset.sum_le_sum fun j _ ↦
          abs_integral_sub_le_of_pointwise (hξ n j) hg hgK (hpt ε hε (min_le_left _ _))
    _ = C * ε * ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P + M * ∑ j, P.real {ω | ε < |ξ n j ω|} := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ η * (∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P + 1) := by linarith

/-- Markov's inequality for a bounded nonnegative function `F` with `F ≥ κ` on `{|x| > ε}`. -/
lemma mul_measureReal_lt_abs_le_integral {X : Ω → ℝ} (hX : Measurable X) {F : ℝ → ℝ}
    (hF : Measurable F) {K : ℝ} (hFK : ∀ x, |F x| ≤ K) (hF0 : ∀ x, 0 ≤ F x) {ε κ : ℝ}
    (hκ : ∀ x, ε < |x| → κ ≤ F x) :
    κ * P.real {ω | ε < |X ω|} ≤ ∫ ω, F (X ω) ∂P := by
  have hs : MeasurableSet {ω | ε < |X ω|} := measurableSet_lt measurable_const (by fun_prop)
  have h1 : κ * P.real {ω | ε < |X ω|} = ∫ ω, {ω | ε < |X ω|}.indicator (fun _ ↦ κ) ω ∂P := by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]
  rw [h1]
  refine integral_mono ((integrable_const κ).indicator hs)
    (integrable_comp_of_abs_le hX hF hFK) fun ω ↦ ?_
  by_cases h : ε < |X ω|
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte]
    exact hκ _ h
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte]
    exact hF0 _

omit [IsProbabilityMeasure P] in
/-- If `κ ∑_j P{|ξ n j| > ε} ≤ R n` with `κ > 0` and `R n → 0`, then `∑_j P{|ξ n j| > ε} → 0`. -/
lemma tendsto_sum_measureReal_of_le {ε κ : ℝ} (hκ : 0 < κ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, κ * ∑ j, P.real {ω | ε < |ξ n j ω|} ≤ R n) :
    Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ R n / κ) atTop (𝓝 0) := by simpa using hR.div_const κ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun j _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with n hn
  rw [le_div_iff₀ hκ, mul_comm]
  exact hn

/-- Extended and real forms of `∑_j P{|ξ n j| > ε} → 0` agree. -/
lemma tendsto_sum_measure_iff_real (ε : ℝ) :
    Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0) := by
  have hf : ∀ n, ∑ j, P {ω | ε < |ξ n j ω|} ≠ ∞ := fun n ↦
    ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top _ _
  have h := ENNReal.tendsto_toReal_iff (fi := atTop) hf ENNReal.zero_ne_top
  rw [ENNReal.toReal_zero] at h
  rw [← h]
  simp only [measureReal_def, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)]

omit [IsProbabilityMeasure P] [∀ n, Fintype (ι n)] in
/-- Nullness in real form: `sup_j E(|ξ n j| ∧ 1) → 0` gives `E(|ξ n j| ∧ 1) ≤ δ` for all `j`,
eventually. -/
theorem eventually_integral_min_abs_le
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (hξ : ∀ n j, Measurable (ξ n j)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ∫ ω, min |ξ n j ω| 1 ∂P ≤ δ := by
  intro δ hδ
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp hnull) (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδ)] with n hn j
  have h1 : ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P ≤ ENNReal.ofReal δ :=
    (le_iSup (fun j ↦ ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) j).trans hn
  have h2 : ∫ ω, min |ξ n j ω| 1 ∂P = (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ le_min (abs_nonneg _) zero_le_one)
      (by have := hξ n j; fun_prop)]
    congr 1
    apply lintegral_congr
    intro ω
    rw [ENNReal.ofReal_min, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_one]
  rw [h2]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le h1

omit [∀ n, Fintype (ι n)] in
/-- Smallness of the terms `E f(ξ n j)` for `0 ≤ f ≤ L (|x| ∧ 1)` along a null array. -/
theorem eventually_integral_le_of_le_min (hξ : ∀ n j, Measurable (ξ n j))
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf0 : ∀ x, 0 ≤ f x)
    (hfL : ∀ x, f x ≤ L * min |x| 1) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ∫ ω, f (ξ n j ω) ∂P ≤ δ := by
  intro δ hδ
  filter_upwards [eventually_integral_min_abs_le hnull hξ (δ / L) (by positivity)] with n hn j
  have hm : Integrable (fun ω ↦ min |ξ n j ω| 1) P :=
    integrable_comp_of_abs_le (g := fun x ↦ min |x| 1) (hξ n j) (by fun_prop) (K := 1)
      fun x ↦ by rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _
  calc ∫ ω, f (ξ n j ω) ∂P ≤ ∫ ω, L * min |ξ n j ω| 1 ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ hf0 _) (hm.const_mul L)
          (ae_of_all _ fun ω ↦ hfL _)
    _ = L * ∫ ω, min |ξ n j ω| 1 ∂P := integral_const_mul _ _
    _ ≤ L * (δ / L) := mul_le_mul_of_nonneg_left (hn j) hL.le
    _ = δ := by field_simp

end Arrays

/-! ### Laplace transforms of row sums of squares -/

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The Laplace transform of a finite sum of squares of independent variables is the product of
the Laplace transforms. -/
lemma integral_exp_neg_mul_sum_sq {κ : Type*} [Fintype κ] {X : κ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (t : ℝ) :
    ∫ ω, Real.exp (-(t * ∑ j, X j ω ^ 2)) ∂P = ∏ j, ∫ ω, Real.exp (-(t * X j ω ^ 2)) ∂P := by
  have hind2 : iIndepFun (fun j ω ↦ X j ω ^ 2) P :=
    hind.comp (fun _ x ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have h := hind2.mgf_sum (fun j ↦ (hX j).pow_const 2) Finset.univ (t := -t)
  simp only [mgf, Finset.sum_apply, neg_mul] at h
  exact h

/-- `exp (-(t X²))` is integrable for `t ≥ 0`. -/
lemma integrable_exp_neg_mul_sq {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (-(t * X ω ^ 2))) P :=
  integrable_comp_of_abs_le (g := fun x ↦ Real.exp (-(t * x ^ 2))) hX (by fun_prop) (K := 1)
    fun x ↦ by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg ht (sq_nonneg x)

/-- `E exp (-(t X²)) = 1 - E (1 - exp (-(t X²)))`. -/
lemma integral_exp_neg_mul_sq_eq {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp (-(t * X ω ^ 2)) ∂P = 1 - ∫ ω, (1 - Real.exp (-(t * X ω ^ 2))) ∂P := by
  rw [integral_sub (integrable_const 1) (integrable_exp_neg_mul_sq hX ht), integral_const]
  simp

/-- `0 ≤ E (1 - exp (-(t X²))) ≤ 1` for `t ≥ 0`. -/
lemma integral_one_sub_exp_neg_mul_sq_mem {X : Ω → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ ω, (1 - Real.exp (-(t * X ω ^ 2))) ∂P ∧
      ∫ ω, (1 - Real.exp (-(t * X ω ^ 2))) ∂P ≤ 1 := by
  have h1 : ∀ ω, Real.exp (-(t * X ω ^ 2)) ≤ 1 := fun ω ↦ by
    rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg ht (sq_nonneg _)
  constructor
  · exact integral_nonneg fun ω ↦ sub_nonneg.mpr (h1 ω)
  · calc ∫ ω, (1 - Real.exp (-(t * X ω ^ 2))) ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sub_nonneg.mpr (h1 ω)) (integrable_const 1)
            (ae_of_all _ fun ω ↦ by linarith [Real.exp_pos (-(t * X ω ^ 2))])
      _ = 1 := by simp

/-- Bounded Laplace functionals converge along convergence in distribution of nonnegative
variables. -/
lemma tendsto_integral_exp_neg_of_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) P') (hX0 : ∀ n ω, 0 ≤ X n ω) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-(t * X n ω)) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-(t * max (Z ω) 0)) ∂P')) := by
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ Real.exp (-(t * max x 0))) (by fun_prop) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg ht (le_max_right x 0)
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h f
  have hX' : ∀ n ω, max (X n ω) 0 = X n ω := fun n ω ↦ max_eq_left (hX0 n ω)
  simpa [f, hX'] using hlim

/-- If the Laplace transforms of nonnegative variables `Q n` at `1` and `2` converge to those of
the constant `c`, then `Q n → c` in probability (through `E (exp (-Q n) - exp (-c))² → 0`). -/
theorem tendstoInMeasure_const_of_laplace {Q : ℕ → Ω → ℝ} (hQ : ∀ n, Measurable (Q n))
    (hQ0 : ∀ n ω, 0 ≤ Q n ω) {c : ℝ}
    (hL : ∀ t, 0 ≤ t → Tendsto (fun n ↦ ∫ ω, Real.exp (-(t * Q n ω)) ∂P) atTop
      (𝓝 (Real.exp (-(t * c))))) :
    TendstoInMeasure P Q atTop (fun _ ↦ c) := by
  have hint : ∀ n (t : ℝ), 0 ≤ t → Integrable (fun ω ↦ Real.exp (-(t * Q n ω))) P :=
    fun n t ht ↦ Integrable.of_bound (by have := hQ n; fun_prop) 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg ht (hQ0 n ω))
  set e := Real.exp (-c) with he
  have he0 : 0 < e := Real.exp_pos _
  have e1 : ∀ n ω, (Real.exp (-(1 * Q n ω)) - e) ^ 2 =
      Real.exp (-(2 * Q n ω)) - 2 * e * Real.exp (-(1 * Q n ω)) + Real.exp (-(2 * c)) := by
    intro n ω
    rw [he, show -(2 * Q n ω) = -(1 * Q n ω) + -(1 * Q n ω) by ring, Real.exp_add,
      show -(2 * c) = -c + -c by ring, Real.exp_add]
    ring
  have hsqint : ∀ n, Integrable (fun ω ↦ (Real.exp (-(1 * Q n ω)) - e) ^ 2) P := by
    intro n
    have := ((hint n 2 zero_le_two).sub ((hint n 1 zero_le_one).const_mul (2 * e))).add
      (integrable_const (Real.exp (-(2 * c))))
    refine this.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [e1]
  set V : ℕ → ℝ := fun n ↦ ∫ ω, (Real.exp (-(1 * Q n ω)) - e) ^ 2 ∂P with hV_def
  have hVeq : ∀ n, V n = ∫ ω, Real.exp (-(2 * Q n ω)) ∂P -
      2 * e * ∫ ω, Real.exp (-(1 * Q n ω)) ∂P + Real.exp (-(2 * c)) := by
    intro n
    simp only [V, e1]
    have i1 : Integrable (fun ω ↦ Real.exp (-(2 * Q n ω)) - 2 * e * Real.exp (-(1 * Q n ω))) P :=
      (hint n 2 zero_le_two).sub ((hint n 1 zero_le_one).const_mul _)
    have i2 : Integrable (fun ω ↦ 2 * e * Real.exp (-(1 * Q n ω))) P :=
      (hint n 1 zero_le_one).const_mul _
    rw [integral_add i1 (integrable_const _), integral_sub (hint n 2 zero_le_two) i2,
      integral_const_mul, integral_const]
    simp
  have hV : Tendsto V atTop (𝓝 0) := by
    have h := ((hL 2 zero_le_two).sub ((hL 1 zero_le_one).const_mul (2 * e))).add_const
      (Real.exp (-(2 * c)))
    have h0 : Real.exp (-(2 * c)) - 2 * e * Real.exp (-(1 * c)) + Real.exp (-(2 * c)) = 0 := by
      rw [he, one_mul, show -(2 * c) = -c + -c by ring, Real.exp_add]; ring
    rw [h0] at h
    have hVf : V = fun n ↦ ∫ ω, Real.exp (-(2 * Q n ω)) ∂P -
        2 * e * ∫ ω, Real.exp (-(1 * Q n ω)) ∂P + Real.exp (-(2 * c)) := funext hVeq
    rw [hVf]
    exact h
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  set κ := e * (1 - Real.exp (-ε)) with hκ_def
  have hexpε : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hκ : 0 < κ := mul_pos he0 (by linarith)
  have hsub : ∀ n, {ω | ε ≤ dist (Q n ω) c} ⊆
      {ω | κ ^ 2 ≤ (Real.exp (-(1 * Q n ω)) - e) ^ 2} := by
    intro n ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    have key : κ ≤ |Real.exp (-(1 * Q n ω)) - e| := by
      rcases le_abs'.mp hω with h | h
      · have h1 : e * Real.exp ε ≤ Real.exp (-(1 * Q n ω)) := by
          rw [he, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have h2 := Real.add_one_le_exp ε
        have h3 := Real.add_one_le_exp (-ε)
        have h4 : e ≤ e * Real.exp ε := le_mul_of_one_le_right he0.le (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h2 he0.le
        have h6 := mul_le_mul_of_nonneg_left h3 he0.le
        rw [abs_of_nonneg (by linarith), hκ_def]
        nlinarith
      · have h1 : Real.exp (-(1 * Q n ω)) ≤ e * Real.exp (-ε) := by
          rw [he, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have h2 : e * Real.exp (-ε) ≤ e := mul_le_of_le_one_right he0.le hexpε.le
        rw [abs_sub_comm, abs_of_nonneg (by linarith), hκ_def]
        nlinarith
    calc κ ^ 2 ≤ |Real.exp (-(1 * Q n ω)) - e| ^ 2 := pow_le_pow_left₀ hκ.le key 2
      _ = (Real.exp (-(1 * Q n ω)) - e) ^ 2 := sq_abs _
  have hbound : ∀ n, P.real {ω | ε ≤ dist (Q n ω) c} ≤ V n / κ ^ 2 := by
    intro n
    rw [le_div_iff₀ (by positivity), mul_comm]
    calc κ ^ 2 * P.real {ω | ε ≤ dist (Q n ω) c} ≤
          κ ^ 2 * P.real {ω | κ ^ 2 ≤ (Real.exp (-(1 * Q n ω)) - e) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono (hsub n)) (by positivity)
      _ ≤ V n := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
          (hsqint n) _
  have hV' : Tendsto (fun n ↦ V n / κ ^ 2) atTop (𝓝 0) := by
    simpa using hV.div_const (κ ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hV'
    (fun n ↦ measureReal_nonneg) hbound

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ}

/-- Approximation of the Laplace row sums `∑_j E (1 - exp (-(t ξ n j²)))` by `t ∑_j E(ξ n j² ∧ 1)`
under condition (i). -/
lemma approx_laplace (hξ : ∀ n j, Measurable (ξ n j))
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ η > 0, ∀ᶠ n in atTop,
      |∑ j, ∫ ω, (1 - Real.exp (-(t * ξ n j ω ^ 2))) ∂P -
          t * ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P| ≤
        η * (∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P + 1) := by
  refine approx_of_pointwise (g := fun x ↦ 1 - Real.exp (-(t * x ^ 2))) (C := t ^ 2)
    (M := 1 + t) hξ hi (by fun_prop) (K := 1) (fun x ↦ ?_) (ε₀ := 1 / (t + 1)) (by positivity)
    (sq_nonneg t) (by linarith) (fun ε hε hε₀ x ↦ ?_)
  · have h1 : Real.exp (-(t * x ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg ht (sq_nonneg x)
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.exp_pos (-(t * x ^ 2))]
  · have ht1 : 0 < t + 1 := by linarith
    have hε1 : ε ≤ 1 := hε₀.trans (by rw [div_le_one ht1]; linarith)
    have htε : t * ε ≤ 1 := by
      calc t * ε ≤ t * (1 / (t + 1)) := mul_le_mul_of_nonneg_left hε₀ ht
        _ ≤ 1 := by rw [mul_one_div, div_le_one ht1]; linarith
    exact abs_one_sub_exp_sub_le ht hε hε1 htε x

/-- Laplace transforms of the row sums of squares as products. -/
lemma integral_exp_neg_mul_sum_sq_eq_prod (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ ω, Real.exp (-(t * ∑ j, ξ n j ω ^ 2)) ∂P =
      ∏ j, (1 - ∫ ω, (1 - Real.exp (-(t * ξ n j ω ^ 2))) ∂P) := by
  rw [integral_exp_neg_mul_sum_sq (hξ n) (hind n) t]
  exact Finset.prod_congr rfl fun j _ ↦ integral_exp_neg_mul_sq_eq (hξ n j) ht

/-- Laplace transforms of the row sums of squares and sums of `E (1 - exp (-(t ξ n j²)))`. -/
lemma tendsto_laplace_iff_tendsto_sum (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-(t * ∑ j, ξ n j ω ^ 2)) ∂P) atTop (𝓝 (Real.exp (-s))) ↔
      Tendsto (fun n ↦ ∑ j, ∫ ω, (1 - Real.exp (-(t * ξ n j ω ^ 2))) ∂P) atTop (𝓝 s) := by
  simp_rw [integral_exp_neg_mul_sum_sq_eq_prod hξ hind ht]
  refine tendsto_prod_one_sub_iff_tendsto_sum _
    (fun n j ↦ (integral_one_sub_exp_neg_mul_sq_mem ht).1) ?_ s
  have hf0 : ∀ x : ℝ, 0 ≤ 1 - Real.exp (-(t * x ^ 2)) := fun x ↦ by
    have : -(t * x ^ 2) ≤ 0 := neg_nonpos.mpr (mul_nonneg ht (sq_nonneg x))
    linarith [Real.exp_le_one_iff.mpr this]
  exact eventually_integral_le_of_le_min (f := fun x ↦ 1 - Real.exp (-(t * x ^ 2))) hξ hnull
    (by linarith : (0 : ℝ) < t + 1) hf0 (one_sub_exp_le_mul_min_abs_one ht)

/-- Condition (i) and `∑_j E(ξ n j² ∧ 1) → c` give convergence of the Laplace transforms of the row
sums of squares to those of the constant `c`. -/
theorem tendsto_laplace_of_tendsto_sum_min (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0))
    {c : ℝ} (hB : Tendsto (fun n ↦ ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P) atTop (𝓝 c))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-(t * ∑ j, ξ n j ω ^ 2)) ∂P) atTop
      (𝓝 (Real.exp (-(t * c)))) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp
  rw [tendsto_laplace_iff_tendsto_sum hξ hind hnull ht]
  exact (tendsto_iff_of_approx ht' (fun n ↦ Finset.sum_nonneg fun j _ ↦
    integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one) (approx_laplace hξ hi ht) c).mpr hB

/-- Convergence of the Laplace transforms of the row sums of squares to those of a constant `c`
gives condition (i) and `∑_j E(ξ n j² ∧ 1) → c`. -/
theorem of_tendsto_laplace (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0)) {c : ℝ}
    (hL : ∀ t, 0 ≤ t → Tendsto (fun n ↦ ∫ ω, Real.exp (-(t * ∑ j, ξ n j ω ^ 2)) ∂P) atTop
      (𝓝 (Real.exp (-(t * c))))) :
    (∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P) atTop (𝓝 c) := by
  have hD : ∀ t, 0 ≤ t →
      Tendsto (fun n ↦ ∑ j, ∫ ω, (1 - Real.exp (-(t * ξ n j ω ^ 2))) ∂P) atTop (𝓝 (t * c)) :=
    fun t ht ↦ (tendsto_laplace_iff_tendsto_sum hξ hind hnull ht (t * c)).mp (hL t ht)
  have hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0) := by
    intro ε hε
    set F : ℝ → ℝ := fun x ↦ (1 - Real.exp (-(1 * x ^ 2))) ^ 2 with hF_def
    have hF1 : ∀ x, 0 ≤ 1 - Real.exp (-(1 * x ^ 2)) ∧ 1 - Real.exp (-(1 * x ^ 2)) ≤ 1 := by
      intro x
      have h1 : Real.exp (-(1 * x ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]; nlinarith [sq_nonneg x]
      exact ⟨by linarith, by linarith [Real.exp_pos (-(1 * x ^ 2))]⟩
    have hFK : ∀ x, |F x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hF1 x).1 (hF1 x).2
    have hFeq : ∀ x, F x = 2 * (1 - Real.exp (-(1 * x ^ 2))) - (1 - Real.exp (-(2 * x ^ 2))) := by
      intro x
      simp only [hF_def]
      rw [show -(2 * x ^ 2) = -(1 * x ^ 2) + -(1 * x ^ 2) by ring, Real.exp_add]
      ring
    set κ := (1 - Real.exp (-(1 * ε ^ 2))) ^ 2 with hκ_def
    have hκ : 0 < κ := by
      have : Real.exp (-(1 * ε ^ 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      positivity
    have hFκ : ∀ x, ε < |x| → κ ≤ F x := by
      intro x hx
      have hx2 : ε ^ 2 < x ^ 2 := by
        rw [← sq_abs x]; exact pow_lt_pow_left₀ hx hε.le two_ne_zero
      have : Real.exp (-(1 * x ^ 2)) ≤ Real.exp (-(1 * ε ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h0 : 0 ≤ 1 - Real.exp (-(1 * ε ^ 2)) := by
        linarith [Real.exp_le_one_iff.mpr (show -(1 * ε ^ 2) ≤ 0 by nlinarith)]
      exact pow_le_pow_left₀ h0 (by linarith) 2
    have hR : Tendsto (fun n ↦ 2 * ∑ j, ∫ ω, (1 - Real.exp (-(1 * ξ n j ω ^ 2))) ∂P -
        ∑ j, ∫ ω, (1 - Real.exp (-(2 * ξ n j ω ^ 2))) ∂P) atTop (𝓝 0) := by
      have := ((hD 1 zero_le_one).const_mul 2).sub (hD 2 zero_le_two)
      simpa [show 2 * (1 * c) - 2 * c = 0 by ring] using this
    refine tendsto_sum_measureReal_of_le hκ hR (Eventually.of_forall fun n ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hm := mul_measureReal_lt_abs_le_integral (P := P) (hξ n j) (F := F) (by fun_prop) hFK
      (fun x ↦ sq_nonneg _) hFκ
    have hint1 : Integrable (fun ω ↦ 1 - Real.exp (-(1 * ξ n j ω ^ 2))) P :=
      (integrable_const 1).sub (integrable_exp_neg_mul_sq (hξ n j) zero_le_one)
    have hint2 : Integrable (fun ω ↦ 1 - Real.exp (-(2 * ξ n j ω ^ 2))) P :=
      (integrable_const 1).sub (integrable_exp_neg_mul_sq (hξ n j) zero_le_two)
    calc κ * P.real {ω | ε < |ξ n j ω|} ≤ ∫ ω, F (ξ n j ω) ∂P := hm
      _ = 2 * ∫ ω, (1 - Real.exp (-(1 * ξ n j ω ^ 2))) ∂P -
          ∫ ω, (1 - Real.exp (-(2 * ξ n j ω ^ 2))) ∂P := by
        simp_rw [hFeq]
        rw [integral_sub (hint1.const_mul 2) hint2, integral_const_mul]
  refine ⟨hi, ?_⟩
  have h := (tendsto_iff_of_approx one_pos (fun n ↦ Finset.sum_nonneg fun j _ ↦
    integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one) (approx_laplace hξ hi zero_le_one)
    c).mp
  exact h (by simpa using hD 1 zero_le_one)

/-- Under condition (i), a positive lower bound on the Laplace transforms of the row sums of
squares at `1` bounds the row sums `∑_j E(ξ n j² ∧ 1)`. -/
theorem exists_eventually_sum_min_le_of_laplace (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ n in atTop, κ ≤ ∫ ω, Real.exp (-(1 * ∑ j, ξ n j ω ^ 2)) ∂P) :
    ∃ K, ∀ᶠ n in atTop, ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P ≤ K := by
  refine ⟨_, eventually_le_of_approx one_pos (approx_laplace hξ hi zero_le_one) (K := -Real.log κ)
    ?_⟩
  filter_upwards [h] with n hn
  rw [integral_exp_neg_mul_sum_sq_eq_prod hξ hind zero_le_one] at hn
  exact sum_le_neg_log_of_le_prod _ _
    (fun j _ ↦ (integral_one_sub_exp_neg_mul_sq_mem zero_le_one).2) hκ hn

end Laplace

/-! ### Characteristic functions of row sums of symmetric terms -/

/-- Convergence of real sequences viewed in `ℂ`. -/
lemma tendsto_ofReal_iff' {g : ℕ → ℝ} {y : ℝ} :
    Tendsto (fun n ↦ (g n : ℂ)) atTop (𝓝 (y : ℂ)) ↔ Tendsto g atTop (𝓝 y) :=
  ⟨fun h ↦ by simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp h,
    fun h ↦ (Complex.continuous_ofReal.tendsto _).comp h⟩

section CharFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `cos (t X)` is integrable. -/
lemma integrable_cos_mul {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω ↦ Real.cos (t * X ω)) P :=
  integrable_comp_of_abs_le (g := fun x ↦ Real.cos (t * x)) hX (by fun_prop) (K := 1)
    fun x ↦ Real.abs_cos_le_one _

/-- The real part of the characteristic function of a real random variable. -/
lemma re_charFun_map {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
  have hint : Integrable (fun ω ↦ Complex.exp (t * X ω * Complex.I)) P := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop),
    ← RCLike.re_eq_complex_re, ← integral_re hint]
  congr 1
  funext ω
  rw [RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- `E (1 - cos (t X)) = 1 - Re φ_X(t)`. -/
lemma integral_one_sub_cos_eq {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    ∫ ω, (1 - Real.cos (t * X ω)) ∂P = 1 - (charFun (P.map X) t).re := by
  rw [re_charFun_map hX, integral_sub (integrable_const 1) (integrable_cos_mul hX t),
    integral_const]
  simp

/-- `0 ≤ E (1 - cos (t X)) ≤ 2`. -/
lemma integral_one_sub_cos_mem {X : Ω → ℝ} (t : ℝ) :
    0 ≤ ∫ ω, (1 - Real.cos (t * X ω)) ∂P ∧ ∫ ω, (1 - Real.cos (t * X ω)) ∂P ≤ 2 := by
  constructor
  · exact integral_nonneg fun ω ↦ sub_nonneg.mpr (Real.cos_le_one _)
  · calc ∫ ω, (1 - Real.cos (t * X ω)) ∂P ≤ ∫ _ω, (2 : ℝ) ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sub_nonneg.mpr (Real.cos_le_one _))
            (integrable_const 2) (ae_of_all _ fun ω ↦ by linarith [Real.neg_one_le_cos (t * X ω)])
      _ = 2 := by simp

omit [IsProbabilityMeasure P] in
/-- The characteristic function of a symmetric real random variable is real. -/
lemma charFun_map_eq_ofReal_re {X : Ω → ℝ} (hX : Measurable X)
    (hsymm : IdentDistrib X (fun ω ↦ -X ω) P P) (t : ℝ) :
    charFun (P.map X) t = ((charFun (P.map X) t).re : ℂ) := by
  have h1 : P.map X = (P.map X).map (fun x ↦ -1 * x) := by
    rw [Measure.map_map (by fun_prop) hX, hsymm.map_eq]
    congr 1
    funext ω
    simp
  have h2 : charFun (P.map X) t = (starRingEnd ℂ) (charFun (P.map X) t) := by
    conv_lhs => rw [h1]
    rw [charFun_map_mul, neg_one_mul, charFun_neg]
  exact (Complex.conj_eq_iff_re.mp h2.symm).symm

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ}

/-- The characteristic function of a row sum of independent symmetric terms is the real product
`∏_j (1 - E (1 - cos (t ξ n j)))`. -/
lemma charFun_map_sum_eq_prod (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t =
      ((∏ j, (1 - ∫ ω, (1 - Real.cos (t * ξ n j ω)) ∂P) : ℝ) : ℂ) := by
  rw [(hind n).charFun_map_fun_sum_eq_prod (fun j ↦ (hξ n j).aemeasurable), Finset.prod_apply,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [charFun_map_eq_ofReal_re (hξ n j) (hsymm n j), integral_one_sub_cos_eq (hξ n j)]
  simp

/-- Characteristic functions of row sums of symmetric terms and sums of `E (1 - cos (t ξ n j))`. -/
lemma tendsto_charFun_iff_tendsto_sum (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0)) (t s : ℝ) :
    Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t) atTop
        (𝓝 ((Real.exp (-s) : ℝ) : ℂ)) ↔
      Tendsto (fun n ↦ ∑ j, ∫ ω, (1 - Real.cos (t * ξ n j ω)) ∂P) atTop (𝓝 s) := by
  simp_rw [charFun_map_sum_eq_prod hξ hind hsymm]
  rw [tendsto_ofReal_iff']
  refine tendsto_prod_one_sub_iff_tendsto_sum _ (fun n j ↦ (integral_one_sub_cos_mem t).1) ?_ s
  exact eventually_integral_le_of_le_min (f := fun x ↦ 1 - Real.cos (t * x)) hξ hnull
    (by positivity : (0 : ℝ) < t ^ 2 / 2 + 2) (fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
    (one_sub_cos_le_mul_min_abs_one t)

/-- Approximation of `∑_j E (1 - cos (t ξ n j))` by `(t² / 2) ∑_j E(ξ n j² ∧ 1)` under
condition (i). -/
lemma approx_cos (hξ : ∀ n j, Measurable (ξ n j))
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) (t : ℝ) :
    ∀ η > 0, ∀ᶠ n in atTop,
      |∑ j, ∫ ω, (1 - Real.cos (t * ξ n j ω)) ∂P - t ^ 2 / 2 * ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P|
        ≤ η * (∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P + 1) := by
  refine approx_of_pointwise (g := fun x ↦ 1 - Real.cos (t * x)) (C := t ^ 4)
    (M := 2 + t ^ 2 / 2) hξ hi (by fun_prop) (K := 2) (fun x ↦ ?_) (ε₀ := 1 / (|t| + 1))
    (by positivity) (by positivity) (by positivity) (fun ε hε hε₀ x ↦ ?_)
  · rw [abs_le]
    constructor <;> linarith [Real.cos_le_one (t * x), Real.neg_one_le_cos (t * x)]
  · have ht1 : 0 < |t| + 1 := by positivity
    have hε1 : ε ≤ 1 := hε₀.trans (by rw [div_le_one ht1]; linarith [abs_nonneg t])
    have htε : |t| * ε ≤ 1 := by
      calc |t| * ε ≤ |t| * (1 / (|t| + 1)) := mul_le_mul_of_nonneg_left hε₀ (abs_nonneg t)
        _ ≤ 1 := by rw [mul_one_div, div_le_one ht1]; linarith
    exact abs_one_sub_cos_sub_le t hε hε1 htε x

/-- Condition (i) and `∑_j E(ξ n j² ∧ 1) → c` give convergence of the characteristic functions of
the row sums of symmetric terms to that of `N(0, c)`. -/
theorem tendsto_charFun_of_tendsto_sum_min (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0))
    {c : ℝ} (hB : Tendsto (fun n ↦ ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P) atTop (𝓝 c)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t) atTop
      (𝓝 ((Real.exp (-(t ^ 2 / 2 * c)) : ℝ) : ℂ)) := by
  rw [tendsto_charFun_iff_tendsto_sum hξ hind hsymm hnull]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  exact (tendsto_iff_of_approx (by positivity) (fun n ↦ Finset.sum_nonneg fun j _ ↦
    integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one) (approx_cos hξ hi t) c).mpr hB

/-- Under condition (i), a positive lower bound on the real parts of the characteristic functions
of the row sums at some `t ≠ 0` bounds the row sums `∑_j E(ξ n j² ∧ 1)`. -/
theorem exists_eventually_sum_min_le_of_charFun (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0))
    {t : ℝ} (ht : t ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ n in atTop, κ ≤ (charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t).re) :
    ∃ K, ∀ᶠ n in atTop, ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P ≤ K := by
  refine ⟨_, eventually_le_of_approx (by positivity) (approx_cos hξ hi t) (K := -Real.log κ) ?_⟩
  filter_upwards [h, eventually_integral_le_of_le_min (f := fun x ↦ 1 - Real.cos (t * x)) hξ hnull
    (by positivity : (0 : ℝ) < t ^ 2 / 2 + 2) (fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
    (one_sub_cos_le_mul_min_abs_one t) 1 one_pos] with n hn hsmall
  rw [charFun_map_sum_eq_prod hξ hind hsymm, Complex.ofReal_re] at hn
  exact sum_le_neg_log_of_le_prod _ _ (fun j _ ↦ hsmall j) hκ hn

end CharFun

/-! ### Gaussian limits force condition (i) -/

/-- The function `G y = 3 y - 4 sin y + sin y cos y` has derivative `2 (1 - cos y)²`. -/
lemma hasDerivAt_sincComb_aux (y : ℝ) :
    HasDerivAt (fun y ↦ 3 * y - 4 * Real.sin y + Real.sin y * Real.cos y)
      (2 * (1 - Real.cos y) ^ 2) y := by
  have h : HasDerivAt (fun y ↦ 3 * y - 4 * Real.sin y + Real.sin y * Real.cos y)
      (3 * 1 - 4 * Real.cos y + (Real.cos y * Real.cos y + Real.sin y * -Real.sin y)) y :=
    (((hasDerivAt_id' y).const_mul 3).sub ((Real.hasDerivAt_sin y).const_mul 4)).add
      ((Real.hasDerivAt_sin y).mul (Real.hasDerivAt_cos y))
  convert h using 1
  linear_combination Real.sin_sq_add_cos_sq y

/-- `G y = 3 y - 4 sin y + sin y cos y` is strictly increasing on `[0, π]`. -/
lemma strictMonoOn_sincComb_aux :
    StrictMonoOn (fun y ↦ 3 * y - 4 * Real.sin y + Real.sin y * Real.cos y)
      (Set.Icc 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
  · exact (by fun_prop : Continuous fun y ↦
      3 * y - 4 * Real.sin y + Real.sin y * Real.cos y).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_sincComb_aux x).deriv]
    have hc : Real.cos x < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hx.2.le hx.1
      rwa [Real.cos_zero] at this
    have : 0 < 1 - Real.cos x := by linarith
    positivity

/-- `3 - 4 sinc y + sinc (2 y) = G y / y` for `y ≠ 0`. -/
lemma sincComb_eq {y : ℝ} (hy : y ≠ 0) :
    3 - 4 * Real.sinc y + Real.sinc (2 * y) =
      (3 * y - 4 * Real.sin y + Real.sin y * Real.cos y) / y := by
  rw [Real.sinc_of_ne_zero hy, Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hy),
    Real.sin_two_mul]
  field_simp

/-- Lower bound for `3 - 4 sinc y + sinc (2 y)` at `y > 0`. -/
lemma sincComb_ge_of_pos {y e : ℝ} (he : 0 ≤ e) (heπ : e ≤ Real.pi) (hey : e ≤ y) (hy : 0 < y) :
    min 1 ((3 * e - 4 * Real.sin e + Real.sin e * Real.cos e) / Real.pi) ≤
      3 - 4 * Real.sinc y + Real.sinc (2 * y) := by
  rw [sincComb_eq hy.ne']
  have hmono := strictMonoOn_sincComb_aux.monotoneOn
  have hG0 : 0 ≤ 3 * e - 4 * Real.sin e + Real.sin e * Real.cos e := by
    have := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨he, heπ⟩ he
    simpa using this
  rcases le_or_gt Real.pi y with hπ | hπ
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hy, one_mul]
    have h3 := Real.pi_gt_three
    nlinarith [Real.sin_le_one y, Real.neg_one_le_sin y, sq_nonneg (Real.sin y + Real.cos y),
      Real.sin_sq_add_cos_sq y]
  · refine (min_le_right _ _).trans ?_
    have hGe := hmono ⟨he, heπ⟩ ⟨hy.le, hπ.le⟩ hey
    calc (3 * e - 4 * Real.sin e + Real.sin e * Real.cos e) / Real.pi
        ≤ (3 * e - 4 * Real.sin e + Real.sin e * Real.cos e) / y :=
          div_le_div_of_nonneg_left hG0 hy hπ.le
      _ ≤ (3 * y - 4 * Real.sin y + Real.sin y * Real.cos y) / y :=
          div_le_div_of_nonneg_right hGe hy.le

/-- `3 - 4 sinc y + sinc (2 y) ≥ 0`. -/
lemma sincComb_nonneg (y : ℝ) : 0 ≤ 3 - 4 * Real.sinc y + Real.sinc (2 * y) := by
  have key : ∀ y : ℝ, 0 < y → 0 ≤ 3 - 4 * Real.sinc y + Real.sinc (2 * y) := by
    intro y hy
    have := sincComb_ge_of_pos le_rfl Real.pi_pos.le hy.le hy
    simpa using this
  rcases lt_trichotomy y 0 with h | rfl | h
  · have := key (-y) (by linarith)
    rwa [mul_neg, Real.sinc_neg, Real.sinc_neg] at this
  · norm_num [Real.sinc_zero]
  · exact key y h

/-- `3 - 4 sinc y + sinc (2 y)` is bounded below by a positive constant on `{|y| > ε}`. -/
lemma exists_pos_le_sincComb {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ y, ε < |y| → κ ≤ 3 - 4 * Real.sinc y + Real.sinc (2 * y) := by
  set e := min ε Real.pi with he_def
  have he : 0 < e := lt_min hε Real.pi_pos
  have heπ : e ≤ Real.pi := min_le_right _ _
  have hGe : 0 < 3 * e - 4 * Real.sin e + Real.sin e * Real.cos e := by
    have := strictMonoOn_sincComb_aux ⟨le_rfl, Real.pi_pos.le⟩ ⟨he.le, heπ⟩ he
    simpa using this
  refine ⟨min 1 ((3 * e - 4 * Real.sin e + Real.sin e * Real.cos e) / Real.pi),
    lt_min one_pos (div_pos hGe Real.pi_pos), fun y hy ↦ ?_⟩
  have hey : e < |y| := (min_le_left _ _).trans_lt hy
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at hey
    exact sincComb_ge_of_pos he.le heπ hey.le (he.trans hey)
  · rw [abs_of_neg h] at hey
    have := sincComb_ge_of_pos he.le heπ hey.le (he.trans hey)
    rwa [mul_neg, Real.sinc_neg, Real.sinc_neg] at this

section GaussianNecessity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `sinc (R X)` is integrable. -/
lemma integrable_sinc_mul {X : Ω → ℝ} (hX : Measurable X) (R : ℝ) :
    Integrable (fun ω ↦ Real.sinc (R * X ω)) P :=
  integrable_comp_of_abs_le (g := fun x ↦ Real.sinc (R * x)) hX
    (Real.continuous_sinc.comp (continuous_const_mul R)).measurable (K := 1)
    fun _ ↦ Real.abs_sinc_le_one _

/-- Integrating `E (1 - cos (s X))` over `s ∈ [-R, R]` (Fubini through `integral_charFun_Icc`). -/
lemma intervalIntegral_integral_one_sub_cos {X : Ω → ℝ} (hX : Measurable X) {R : ℝ}
    (hR : 0 < R) :
    ∫ s in -R..R, ∫ ω, (1 - Real.cos (s * X ω)) ∂P =
      2 * R * ∫ ω, (1 - Real.sinc (R * X ω)) ∂P := by
  have hsc : Continuous fun x : ℝ ↦ Real.sinc (R * x) :=
    Real.continuous_sinc.comp (continuous_const_mul R)
  have hcf : ∫ s in -R..R, charFun (P.map X) s =
      ((2 * R * ∫ x, Real.sinc (R * x) ∂(P.map X) : ℝ) : ℂ) := by
    rw [integral_charFun_Icc hR]
    norm_cast
  have hre : ∫ s in -R..R, (charFun (P.map X) s).re =
      2 * R * ∫ x, Real.sinc (R * x) ∂(P.map X) := by
    have h1 := Complex.reCLM.intervalIntegral_comp_comm
      (intervalIntegrable_charFun (μ := P.map X) (a := -R) (b := R))
    simp only [Complex.reCLM_apply] at h1
    rw [h1, hcf, Complex.ofReal_re]
  simp_rw [integral_one_sub_cos_eq hX]
  have hcont : Continuous fun s ↦ (charFun (P.map X) s).re :=
    Complex.continuous_re.comp continuous_charFun
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const, hre, integral_map hX.aemeasurable hsc.aestronglyMeasurable,
    integral_sub (integrable_const 1) (integrable_sinc_mul hX R), integral_const]
  simp only [smul_eq_mul, probReal_univ, mul_one, sub_neg_eq_add]
  ring

/-- Convergence of characteristic functions to a function continuous at `0` gives a uniform lower
bound `1/2` on their real parts near `0` (tightness and equicontinuity). -/
lemma exists_pos_forall_re_charFun_ge {X : ℕ → Ω → ℝ} {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop (𝓝 (f t))) :
    ∃ r > 0, ∀ n t, |t| < r → 1 / 2 ≤ (charFun (P.map (X n)) t).re := by
  have ht : IsTightMeasureSet (Set.range fun n ↦ P.map (X n)) :=
    isTightMeasureSet_of_tendsto_charFun hf h
  have hU := uniformEquicontinuous_charFun_of_isTightMeasureSet
    (fun n ↦ (⟨P.map (X n), inferInstance⟩ : ProbabilityMeasure ℝ)) ht
  obtain ⟨δ, hδ, hδ'⟩ := Metric.equicontinuousAt_iff.mp (hU.equicontinuous 0) (1 / 2)
    (by norm_num)
  refine ⟨δ, hδ, fun n t ht ↦ ?_⟩
  have h1 := hδ' t (by rwa [Real.dist_eq, sub_zero]) n
  simp only [ProbabilityMeasure.coe_mk, charFun_zero, probReal_univ, Complex.ofReal_one,
    Complex.dist_eq] at h1
  have h2 := Complex.abs_re_le_norm (1 - charFun (P.map (X n)) t)
  rw [Complex.sub_re, Complex.one_re] at h2
  linarith [le_abs_self (1 - (charFun (P.map (X n)) t).re)]

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ}

/-- [kallenberg2021], Theorem 6.12, necessity of condition (i): if the characteristic functions of
the row sums of a symmetric null array converge to that of `N(0, c)`, then condition (i) holds and
`∑_j E(ξ n j² ∧ 1) → c`. -/
theorem of_tendsto_charFun (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0)) {c : ℝ}
    (hΦ : ∀ t, Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t) atTop
      (𝓝 ((Real.exp (-(t ^ 2 / 2 * c)) : ℝ) : ℂ))) :
    (∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P) atTop (𝓝 c) := by
  set h : ℕ → ℝ → ℝ := fun n s ↦ ∑ j, ∫ ω, (1 - Real.cos (s * ξ n j ω)) ∂P with h_def
  have hh : ∀ t, Tendsto (fun n ↦ h n t) atTop (𝓝 (t ^ 2 / 2 * c)) :=
    fun t ↦ (tendsto_charFun_iff_tendsto_sum hξ hind hsymm hnull t _).mp (hΦ t)
  have hh0 : ∀ n s, 0 ≤ h n s := fun n s ↦
    Finset.sum_nonneg fun j _ ↦ (integral_one_sub_cos_mem s).1
  have hcontj : ∀ n j, Continuous fun s ↦ ∫ ω, (1 - Real.cos (s * ξ n j ω)) ∂P := by
    intro n j
    have e : (fun s ↦ ∫ ω, (1 - Real.cos (s * ξ n j ω)) ∂P) =
        fun s ↦ 1 - (charFun (P.map (ξ n j)) s).re :=
      funext fun s ↦ integral_one_sub_cos_eq (hξ n j) s
    rw [e]
    exact continuous_const.sub (Complex.continuous_re.comp continuous_charFun)
  have hcont : ∀ n, Continuous (h n) := fun n ↦ continuous_finsetSum _ fun j _ ↦ hcontj n j
  -- a uniform lower bound for the characteristic functions near `0`
  obtain ⟨r₀, hr₀, hre⟩ := exists_pos_forall_re_charFun_ge
    (X := fun n ω ↦ ∑ j, ξ n j ω) (f := fun t ↦ ((Real.exp (-(t ^ 2 / 2 * c)) : ℝ) : ℂ))
    (by fun_prop) hΦ
  -- hence a uniform bound `h n s ≤ log 2` for `|s| < r₀`
  have hbound : ∀ᶠ n in atTop, ∀ s, |s| < r₀ → h n s ≤ Real.log 2 := by
    filter_upwards [eventually_integral_min_abs_le hnull hξ (1 / (r₀ ^ 2 / 2 + 2))
      (by positivity)] with n hn s hs
    have hs2 : s ^ 2 ≤ r₀ ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs.le 2
    have hle1 : ∀ j, ∫ ω, (1 - Real.cos (s * ξ n j ω)) ∂P ≤ 1 := by
      intro j
      have hm : Integrable (fun ω ↦ min |ξ n j ω| 1) P :=
        integrable_comp_of_abs_le (g := fun x ↦ min |x| 1) (hξ n j) (by fun_prop) (K := 1)
          fun x ↦ by rw [abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _
      calc ∫ ω, (1 - Real.cos (s * ξ n j ω)) ∂P ≤ ∫ ω, (s ^ 2 / 2 + 2) * min |ξ n j ω| 1 ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sub_nonneg.mpr (Real.cos_le_one _))
              (hm.const_mul _) (ae_of_all _ fun ω ↦ one_sub_cos_le_mul_min_abs_one s (ξ n j ω))
        _ = (s ^ 2 / 2 + 2) * ∫ ω, min |ξ n j ω| 1 ∂P := integral_const_mul _ _
        _ ≤ (r₀ ^ 2 / 2 + 2) * (1 / (r₀ ^ 2 / 2 + 2)) :=
            mul_le_mul (by linarith) (hn j)
              (integral_nonneg fun ω ↦ le_min (abs_nonneg _) zero_le_one) (by positivity)
        _ = 1 := by field_simp
    have hprod := hre n s hs
    rw [charFun_map_sum_eq_prod hξ hind hsymm, Complex.ofReal_re] at hprod
    have := sum_le_neg_log_of_le_prod _ _ (fun j _ ↦ hle1 j) (by norm_num) hprod
    rwa [one_div, Real.log_inv, neg_neg] at this
  -- dominated convergence on `[-r, r]` for `4 h n s - h n (2 s) → 0`
  set r := r₀ / 4 with hr_def
  have hr : 0 < r := by positivity
  have hDCT : Tendsto (fun n ↦ ∫ s in -r..r, (4 * h n s - h n (2 * s))) atTop (𝓝 0) := by
    have hlim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := atTop) (μ := volume) (a := -r) (b := r) (f := fun _ ↦ (0 : ℝ))
      (F := fun n s ↦ 4 * h n s - h n (2 * s)) (fun _ ↦ 5 * Real.log 2)
      (Eventually.of_forall fun n ↦ (((hcont n).const_mul 4).sub
        ((hcont n).comp (continuous_const_mul 2))).aestronglyMeasurable)
      ?_ intervalIntegrable_const ?_
    · simpa using hlim
    · filter_upwards [hbound] with n hn
      refine ae_of_all _ fun s hs ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hs
      have hs' : |s| ≤ r := abs_le.mpr ⟨hs.1.le, hs.2⟩
      have h1 := hn s (by linarith)
      have h2 := hn (2 * s) (by rw [abs_mul, abs_two]; linarith)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hh0 n s, hh0 n (2 * s)]
    · refine ae_of_all _ fun s _ ↦ ?_
      have := ((hh s).const_mul 4).sub (hh (2 * s))
      convert this using 2
      ring
  -- the integral identity
  have hsinc_int : ∀ n j (R : ℝ), Integrable (fun ω ↦ 1 - Real.sinc (R * ξ n j ω)) P :=
    fun n j R ↦ (integrable_const 1).sub (integrable_sinc_mul (hξ n j) R)
  have hident : ∀ n, ∫ s in -r..r, (4 * h n s - h n (2 * s)) =
      2 * r * ∑ j, ∫ ω, (3 - 4 * Real.sinc (r * ξ n j ω) + Real.sinc (2 * (r * ξ n j ω))) ∂P := by
    intro n
    have hint1 : IntervalIntegrable (fun s ↦ 4 * h n s) volume (-r) r :=
      ((hcont n).const_mul 4).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s ↦ h n (2 * s)) volume (-r) r :=
      ((hcont n).comp (continuous_const_mul 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    have e1 : ∫ s in -r..r, h n s = ∑ j, 2 * r * ∫ ω, (1 - Real.sinc (r * ξ n j ω)) ∂P := by
      simp only [h_def]
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hcontj n j).intervalIntegrable _ _]
      exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral_integral_one_sub_cos (hξ n j) hr
    have e2 : ∫ s in -r..r, h n (2 * s) =
        ∑ j, 2 * r * ∫ ω, (1 - Real.sinc (r * (2 * ξ n j ω))) ∂P := by
      simp only [h_def]
      rw [intervalIntegral.integral_finsetSum fun j _ ↦
        (show Continuous fun s ↦ ∫ ω, (1 - Real.cos (2 * s * ξ n j ω)) ∂P from
          (hcontj n j).comp (continuous_const_mul 2)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← intervalIntegral_integral_one_sub_cos (P := P) (X := fun ω ↦ 2 * ξ n j ω)
        ((hξ n j).const_mul 2) hr]
      congr 1
      funext s
      congr 1
      funext ω
      ring_nf
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint3 : Integrable (fun ω ↦ 4 * (1 - Real.sinc (r * ξ n j ω))) P :=
      (hsinc_int n j r).const_mul 4
    have hint4 : Integrable (fun ω ↦ 1 - Real.sinc (r * (2 * ξ n j ω))) P :=
      (integrable_const 1).sub (integrable_sinc_mul ((hξ n j).const_mul 2) r)
    have e3 : ∫ ω, (3 - 4 * Real.sinc (r * ξ n j ω) + Real.sinc (2 * (r * ξ n j ω))) ∂P =
        ∫ ω, (4 * (1 - Real.sinc (r * ξ n j ω)) - (1 - Real.sinc (r * (2 * ξ n j ω)))) ∂P := by
      congr 1
      funext ω
      rw [show r * (2 * ξ n j ω) = 2 * (r * ξ n j ω) by ring]
      ring
    rw [e3, integral_sub hint3 hint4, integral_const_mul]
    ring
  -- condition (i)
  have hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨κ, hκ, hκle⟩ := exists_pos_le_sincComb (mul_pos hr hε)
    have hR : Tendsto (fun n ↦ ∑ j, ∫ ω,
        (3 - 4 * Real.sinc (r * ξ n j ω) + Real.sinc (2 * (r * ξ n j ω))) ∂P) atTop (𝓝 0) := by
      have e : (fun n ↦ ∑ j, ∫ ω,
          (3 - 4 * Real.sinc (r * ξ n j ω) + Real.sinc (2 * (r * ξ n j ω))) ∂P) =
          fun n ↦ (∫ s in -r..r, (4 * h n s - h n (2 * s))) / (2 * r) := by
        funext n
        rw [hident n, mul_div_cancel_left₀ _ (by positivity : (2 * r) ≠ 0)]
      rw [e]
      simpa using hDCT.div_const (2 * r)
    refine tendsto_sum_measureReal_of_le hκ hR (Eventually.of_forall fun n ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hFc : Continuous fun x : ℝ ↦ 3 - 4 * Real.sinc (r * x) + Real.sinc (2 * (r * x)) :=
      (continuous_const.sub (continuous_const.mul
        (Real.continuous_sinc.comp (continuous_const_mul r)))).add
        (Real.continuous_sinc.comp ((continuous_const_mul r).const_mul 2))
    refine mul_measureReal_lt_abs_le_integral (hξ n j)
      (F := fun x ↦ 3 - 4 * Real.sinc (r * x) + Real.sinc (2 * (r * x))) hFc.measurable
      (K := 8) (fun x ↦ ?_) (fun x ↦ sincComb_nonneg _) (fun x hx ↦ hκle _ ?_)
    · rw [abs_le]
      constructor <;> linarith [Real.sinc_le_one (r * x), Real.neg_one_le_sinc (r * x),
        Real.sinc_le_one (2 * (r * x)), Real.neg_one_le_sinc (2 * (r * x))]
    · rw [abs_mul, abs_of_pos hr]
      exact mul_lt_mul_of_pos_left hx hr
  refine ⟨hi, ?_⟩
  exact (tendsto_iff_of_approx (by norm_num : (0 : ℝ) < 1 ^ 2 / 2) (fun n ↦ Finset.sum_nonneg
    fun j _ ↦ integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one) (approx_cos hξ hi 1)
    c).mp (hh 1)

end GaussianNecessity

/-! ### The statements of [kallenberg2021], Theorem 6.12 -/

/-- The characteristic function of `N(0, c)`. -/
lemma charFun_gaussianReal_zero (c : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 c) t = ((Real.exp (-(t ^ 2 / 2 * (c : ℝ))) : ℝ) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The modulus of the characteristic function of `N(b, v)`. -/
lemma norm_charFun_gaussianReal (b : ℝ) (v : ℝ≥0) (t : ℝ) :
    ‖charFun (gaussianReal b v) t‖ = Real.exp (-(t ^ 2 / 2 * (v : ℝ))) := by
  have e : (t : ℂ) * (b : ℂ) * Complex.I - ((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
      ((-(t ^ 2 / 2 * (v : ℝ)) : ℝ) : ℂ) + ((t * b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [charFun_gaussianReal, e, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- If a nonnegative sequence does not tend to `0`, a subsequence stays above some `η > 0`. -/
lemma exists_strictMono_le_of_not_tendsto {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (h : ¬ Tendsto u atTop (𝓝 0)) :
    ∃ η > 0, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, η ≤ u (φ k) := by
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hfreq' : ∃ᶠ n in atTop, η ≤ u n := hfreq.mono fun n hn ↦ by
    by_contra h'
    exact hn (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
      exact lt_of_not_ge h'))
  obtain ⟨φ, hφ, hφη⟩ := extraction_of_frequently_atTop hfreq'
  exact ⟨η, hη, φ, hφ, hφη⟩

section Statements

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A subsequence of a tight sequence of real random variables converges in distribution. -/
lemma exists_subseq_tendstoInDistribution_of_tight {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (ht : IsTightMeasureSet (Set.range fun n ↦ P.map (X n))) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν : ProbabilityMeasure ℝ,
      TendstoInDistribution (fun k ↦ X (φ (ψ k))) atTop id (fun _ ↦ P) (ν : Measure ℝ) := by
  set μ : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (X n), inferInstance⟩ with hμ_def
  have hset : {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ Set.range μ} =
      Set.range fun n ↦ P.map (X n) := by
    ext m
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨μ n, ⟨n, rfl⟩, rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [hset]; exact ht)
  obtain ⟨ν, _, ψ, hψ, hlim⟩ :=
    hc.isSeqCompact (x := fun k ↦ μ (φ k)) fun k ↦ subset_closure (Set.mem_range_self (φ k))
  refine ⟨ψ, hψ, ν, ⟨fun k ↦ (hX _).aemeasurable, aemeasurable_id, ?_⟩⟩
  have e : (⟨(ν : Measure ℝ).map id, inferInstance⟩ : ProbabilityMeasure ℝ) = ν :=
    Subtype.ext Measure.map_id
  rw [e]
  exact hlim

/-- Convergence in probability of nonnegative variables to `c ≥ 0` gives convergence of the Laplace
transforms. -/
lemma tendsto_laplace_of_tendstoInMeasure {Q : ℕ → Ω → ℝ} (hQ : ∀ n, Measurable (Q n))
    (hQ0 : ∀ n ω, 0 ≤ Q n ω) {c : ℝ} (hc : 0 ≤ c) (h : TendstoInMeasure P Q atTop (fun _ ↦ c))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-(t * Q n ω)) ∂P) atTop (𝓝 (Real.exp (-(t * c)))) := by
  have := tendsto_integral_exp_neg_of_tendstoInDistribution
    (h.tendstoInDistribution fun n ↦ (hQ n).aemeasurable) hQ0 ht
  simpa [max_eq_left hc] using this

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ}

omit [IsProbabilityMeasure P] [∀ n, Fintype (ι n)] in
lemma measurable_sum_row (hξ : ∀ n j, Measurable (ξ n j)) [∀ n, Fintype (ι n)] (n : ℕ) :
    Measurable (fun ω ↦ ∑ j, ξ n j ω) :=
  Finset.measurable_fun_sum _ fun j _ ↦ hξ n j

omit [IsProbabilityMeasure P] [∀ n, Fintype (ι n)] in
lemma measurable_sum_sq_row (hξ : ∀ n j, Measurable (ξ n j)) [∀ n, Fintype (ι n)] (n : ℕ) :
    Measurable (fun ω ↦ ∑ j, ξ n j ω ^ 2) :=
  Finset.measurable_fun_sum _ fun j _ ↦ (hξ n j).pow_const 2

/-- [kallenberg2021], Theorem 6.12, criterion (helper form, symmetry not needed): the row sums of
squares of a null array converge in probability to `c ≥ 0` iff (i) and (ii) hold. -/
theorem tendstoInMeasure_sum_sq_iff (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0)) {c : ℝ} (hc : 0 ≤ c) :
    TendstoInMeasure P (fun n ω ↦ ∑ j, ξ n j ω ^ 2) atTop (fun _ ↦ c) ↔
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω, min (ξ n j ω ^ 2) 1 ∂P) atTop (𝓝 c) := by
  have hQ0 : ∀ n ω, 0 ≤ ∑ j, ξ n j ω ^ 2 := fun n ω ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  simp_rw [tendsto_sum_measure_iff_real]
  constructor
  · intro h
    exact of_tendsto_laplace hξ hind hnull fun t ht ↦
      tendsto_laplace_of_tendstoInMeasure (measurable_sum_sq_row hξ) hQ0 hc h ht
  · rintro ⟨hi, hB⟩
    exact tendstoInMeasure_const_of_laplace (measurable_sum_sq_row hξ) hQ0 fun t ht ↦
      tendsto_laplace_of_tendsto_sum_min hξ hind hnull hi hB ht

/-- [kallenberg2021], Theorem 6.12, first equivalence (helper form). -/
theorem tendstoInDistribution_gaussian_iff_tendstoInMeasure_sum_sq {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    {c : ℝ≥0} {Z : Ω' → ℝ} (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 c) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      TendstoInMeasure P (fun n ω ↦ ∑ j, ξ n j ω ^ 2) atTop (fun _ ↦ (c : ℝ)) := by
  have hcf : ∀ t, charFun (P'.map Z) t = ((Real.exp (-(t ^ 2 / 2 * (c : ℝ))) : ℝ) : ℂ) :=
    fun t ↦ by rw [hZlaw.map_eq, charFun_gaussianReal_zero]
  rw [tendstoInMeasure_sum_sq_iff hξ hind hnull c.coe_nonneg,
    tendstoInDistribution_iff_tendsto_charFun
      (fun n ↦ (measurable_sum_row hξ n).aemeasurable) hZ.aemeasurable]
  simp_rw [hcf, tendsto_sum_measure_iff_real]
  constructor
  · exact of_tendsto_charFun hξ hind hsymm hnull
  · rintro ⟨hi, hB⟩
    exact tendsto_charFun_of_tendsto_sum_min hξ hind hsymm hnull hi hB

/-- [kallenberg2021], Theorem 6.12, tight sums (helper form). -/
theorem tendsto_sum_measure_iff_forall_limit_gaussian (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map (fun ω ↦ ∑ j, ξ n j ω))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun k ω ↦ ∑ j, ξ (φ k) j ω) atTop id (fun _ ↦ P)
          (ν : Measure ℝ) →
        ∃ (b : ℝ) (v : ℝ≥0), (ν : Measure ℝ) = gaussianReal b v := by
  simp_rw [tendsto_sum_measure_iff_real]
  constructor
  · intro hi φ hφ ν hν
    have hcf : ∀ t, Tendsto (fun k ↦ charFun (P.map (fun ω ↦ ∑ j, ξ (φ k) j ω)) t) atTop
        (𝓝 (charFun (ν : Measure ℝ) t)) := fun t ↦ by
      simpa only [Measure.map_id] using hν.tendsto_charFun t
    obtain ⟨r, hr, hre⟩ := exists_pos_forall_re_charFun_ge
      (X := fun k ω ↦ ∑ j, ξ (φ k) j ω) (f := charFun (ν : Measure ℝ))
      continuous_charFun.continuousAt hcf
    obtain ⟨K, hK⟩ := exists_eventually_sum_min_le_of_charFun (fun k ↦ hξ (φ k))
      (fun k ↦ hind (φ k)) (fun k ↦ hsymm (φ k)) (hnull.comp hφ.tendsto_atTop)
      (fun ε hε ↦ (hi ε hε).comp hφ.tendsto_atTop) (t := r / 2) (by positivity)
      (by norm_num : (0 : ℝ) < 1 / 2) (Eventually.of_forall fun k ↦ hre k (r / 2)
        (by rw [abs_of_pos (by positivity)]; linarith))
    obtain ⟨a, ha, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_Icc (0 : ℝ) K) (hK.mono fun k hk ↦ ⟨Finset.sum_nonneg fun j _ ↦
        integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one, hk⟩).frequently
    rw [closure_Icc] at ha
    have hcf'' := tendsto_charFun_of_tendsto_sum_min (fun k ↦ hξ (φ (ψ k)))
      (fun k ↦ hind (φ (ψ k))) (fun k ↦ hsymm (φ (ψ k)))
      (hnull.comp (hφ.comp hψ).tendsto_atTop)
      (fun ε hε ↦ (hi ε hε).comp (hφ.comp hψ).tendsto_atTop) hlim
    set v : ℝ≥0 := ⟨a, ha.1⟩ with hv_def
    refine ⟨0, v, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
    rw [charFun_gaussianReal_zero]
    exact tendsto_nhds_unique ((hcf t).comp hψ.tendsto_atTop) (hcf'' t)
  · intro hlim ε hε
    by_contra hcon
    obtain ⟨η, hη, φ, hφ, hφη⟩ := exists_strictMono_le_of_not_tendsto
      (fun n ↦ Finset.sum_nonneg fun j _ ↦ measureReal_nonneg) hcon
    obtain ⟨ψ, hψ, ν, hν⟩ := exists_subseq_tendstoInDistribution_of_tight
      (measurable_sum_row hξ) htight φ
    obtain ⟨b, v, hbv⟩ := hlim (φ ∘ ψ) (hφ.comp hψ) ν hν
    have hcf : ∀ t, Tendsto (fun k ↦ charFun (P.map (fun ω ↦ ∑ j, ξ (φ (ψ k)) j ω)) t) atTop
        (𝓝 (charFun (gaussianReal b v) t)) := fun t ↦ by
      rw [← hbv]
      simpa only [Measure.map_id] using hν.tendsto_charFun t
    have hnull'' := hnull.comp (hφ.comp hψ).tendsto_atTop
    have hcf' : ∀ t, Tendsto (fun k ↦ charFun (P.map (fun ω ↦ ∑ j, ξ (φ (ψ k)) j ω)) t) atTop
        (𝓝 ((Real.exp (-(t ^ 2 / 2 * (v : ℝ))) : ℝ) : ℂ)) := by
      intro t
      have hn := (hcf t).norm
      rw [norm_charFun_gaussianReal] at hn
      have hev : ∀ᶠ k in atTop,
          ((‖charFun (P.map (fun ω ↦ ∑ j, ξ (φ (ψ k)) j ω)) t‖ : ℝ) : ℂ) =
            charFun (P.map (fun ω ↦ ∑ j, ξ (φ (ψ k)) j ω)) t := by
        filter_upwards [eventually_integral_le_of_le_min (f := fun x ↦ 1 - Real.cos (t * x))
          (fun k ↦ hξ (φ (ψ k))) hnull'' (by positivity : (0 : ℝ) < t ^ 2 / 2 + 2)
          (fun x ↦ sub_nonneg.mpr (Real.cos_le_one _)) (one_sub_cos_le_mul_min_abs_one t) 1
          one_pos] with k hk
        rw [charFun_map_sum_eq_prod (fun k ↦ hξ (φ (ψ k))) (fun k ↦ hind (φ (ψ k)))
          (fun k ↦ hsymm (φ (ψ k))), Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ by linarith [hk j])]
      exact ((Complex.continuous_ofReal.tendsto _).comp hn).congr' hev
    have h0 := (of_tendsto_charFun (fun k ↦ hξ (φ (ψ k))) (fun k ↦ hind (φ (ψ k)))
      (fun k ↦ hsymm (φ (ψ k))) hnull'' hcf').1 ε hε
    have := ge_of_tendsto' h0 fun k ↦ hφη (ψ k)
    linarith

/-- [kallenberg2021], Theorem 6.12, tight sums of squares (helper form, symmetry not needed). -/
theorem tendsto_sum_measure_iff_forall_limit_dirac (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map (fun ω ↦ ∑ j, ξ n j ω ^ 2))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun k ω ↦ ∑ j, ξ (φ k) j ω ^ 2) atTop id (fun _ ↦ P)
          (ν : Measure ℝ) →
        ∃ a : ℝ, (ν : Measure ℝ) = Measure.dirac a := by
  have hQ0 : ∀ n ω, 0 ≤ ∑ j, ξ n j ω ^ 2 := fun n ω ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  simp_rw [tendsto_sum_measure_iff_real]
  constructor
  · intro hi φ hφ ν hν
    have hL := tendsto_integral_exp_neg_of_tendstoInDistribution hν (fun k ω ↦ hQ0 (φ k) ω)
      zero_le_one
    have hLpos : 0 < ∫ x, Real.exp (-(1 * max (id x) 0)) ∂(ν : Measure ℝ) := by
      refine integral_exp_pos (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_))
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg zero_le_one (le_max_right _ _)
    obtain ⟨K, hK⟩ := exists_eventually_sum_min_le_of_laplace (fun k ↦ hξ (φ k))
      (fun k ↦ hind (φ k)) (fun ε hε ↦ (hi ε hε).comp hφ.tendsto_atTop) (half_pos hLpos)
      (hL.eventually (le_mem_nhds (half_lt_self hLpos)))
    obtain ⟨a, ha, ψ, hψ, hlim⟩ := tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_Icc (0 : ℝ) K) (hK.mono fun k hk ↦ ⟨Finset.sum_nonneg fun j _ ↦
        integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one, hk⟩).frequently
    rw [closure_Icc] at ha
    have hQP := tendstoInMeasure_const_of_laplace (fun k ↦ measurable_sum_sq_row hξ (φ (ψ k)))
      (fun k ω ↦ hQ0 (φ (ψ k)) ω) fun t ht ↦ tendsto_laplace_of_tendsto_sum_min
        (fun k ↦ hξ (φ (ψ k))) (fun k ↦ hind (φ (ψ k))) (hnull.comp (hφ.comp hψ).tendsto_atTop)
        (fun ε hε ↦ (hi ε hε).comp (hφ.comp hψ).tendsto_atTop) hlim ht
    have hD1 := hQP.tendstoInDistribution fun k ↦ (measurable_sum_sq_row hξ (φ (ψ k))).aemeasurable
    have hD2 : TendstoInDistribution (fun k ω ↦ ∑ j, ξ (φ (ψ k)) j ω ^ 2) atTop id (fun _ ↦ P)
        (ν : Measure ℝ) :=
      ⟨fun k ↦ (measurable_sum_sq_row hξ (φ (ψ k))).aemeasurable, aemeasurable_id,
        hν.tendsto.comp hψ.tendsto_atTop⟩
    have h := tendstoInDistribution_unique _ hD2 hD1
    rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h
    exact ⟨a, h⟩
  · intro hlim ε hε
    by_contra hcon
    obtain ⟨η, hη, φ, hφ, hφη⟩ := exists_strictMono_le_of_not_tendsto
      (fun n ↦ Finset.sum_nonneg fun j _ ↦ measureReal_nonneg) hcon
    obtain ⟨ψ, hψ, ν, hν⟩ := exists_subseq_tendstoInDistribution_of_tight
      (measurable_sum_sq_row hξ) htight φ
    obtain ⟨a, ha⟩ := hlim (φ ∘ ψ) (hφ.comp hψ) ν hν
    have hL : ∀ t, 0 ≤ t → Tendsto (fun k ↦ ∫ ω, Real.exp (-(t * ∑ j, ξ (φ (ψ k)) j ω ^ 2)) ∂P)
        atTop (𝓝 (Real.exp (-(t * max a 0)))) := by
      intro t ht
      have := tendsto_integral_exp_neg_of_tendstoInDistribution hν
        (fun k ω ↦ hQ0 (φ (ψ k)) ω) ht
      rwa [ha, integral_dirac] at this
    have h0 := (of_tendsto_laplace (fun k ↦ hξ (φ (ψ k))) (fun k ↦ hind (φ (ψ k)))
      (hnull.comp (hφ.comp hψ).tendsto_atTop) hL).1 ε hε
    have := ge_of_tendsto' h0 fun k ↦ hφη (ψ k)
    linarith

end Statements

end Kallenberg.Internal.LimitTheorems.SymmetricArray
