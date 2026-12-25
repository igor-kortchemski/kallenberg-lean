/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Auxiliary results ([kallenberg2021], 6.13, 6.16)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.NullArrays`: the fair coin on
`Bool` (for the counterexample to the literal reading of 6.13), Taylor bounds for characteristic
functions, comparison of products with exponentials of sums, the Lindeberg–Feller theorem for
triangular arrays with finite rows, symmetrization and the removal of the Gaussian part, and Theorem
6.16 for finite rows. -/

set_option linter.style.longFile 3700

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.LimitTheorems.Lind

/-! ### The fair coin on `Bool` -/

/-- The fair coin on `Bool` is a probability measure. -/
lemma isProbabilityMeasure_coin :
    IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) : Measure Bool) :=
  ⟨by rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- Integrals against the fair coin on `Bool`. -/
lemma integral_coin (f : Bool → ℝ) :
    ∫ ω, f ω ∂((2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) : Measure Bool) =
      (f true + f false) / 2 := by
  rw [integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-! ### Elementary real and complex bounds -/

/-- A nonnegative sequence that is eventually below every positive bound tends to `0`. -/
lemma tendsto_zero_of_forall_eventually_le {u : ℕ → ℝ} (h0 : ∀ᶠ n in atTop, 0 ≤ u n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u n ≤ δ) : Tendsto u atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  filter_upwards [h0, h (η / 2) (half_pos hη)] with n hn1 hn2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn1]
  linarith

/-- First-order Taylor bound for `exp (i u)`. -/
lemma norm_cexp_mul_I_sub_one_sub_le (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I‖ ≤ u ^ 2 / 2 := by
  have h := Kallenberg.exp_mul_I_taylor_bound u 1
  have hs : ∑ k ∈ Finset.range (1 + 1), ((u : ℂ) * Complex.I) ^ k / ((k.factorial : ℕ) : ℂ) =
      1 + u * Complex.I := by
    simp [Finset.sum_range_succ]
  have h' : ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I)‖ ≤
      |u| ^ (1 + 1) / (((1 + 1).factorial : ℕ) : ℝ) := by
    rw [← hs]
    exact h.trans (min_le_right _ _)
  calc ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I‖
      = ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I)‖ := by ring_nf
    _ ≤ _ := h'
    _ = u ^ 2 / 2 := by norm_num [sq_abs, Nat.factorial]

/-- Second-order Taylor bound for `exp (i u)`. -/
lemma norm_cexp_mul_I_sub_taylor_two_le (u : ℝ) :
    ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I + (u : ℂ) ^ 2 / 2‖ ≤
      min (u ^ 2) (|u| ^ 3 / 6) := by
  have h := Kallenberg.exp_mul_I_taylor_bound u 2
  have hs : ∑ k ∈ Finset.range (2 + 1), ((u : ℂ) * Complex.I) ^ k / ((k.factorial : ℕ) : ℂ) =
      1 + u * Complex.I - (u : ℂ) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, mul_pow, Nat.factorial]
    ring
  have h' : ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤
      min (2 * |u| ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ))
        (|u| ^ (2 + 1) / (((2 + 1).factorial : ℕ) : ℝ)) := by
    rw [← hs]
    exact h
  calc ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I + (u : ℂ) ^ 2 / 2‖
      = ‖Complex.exp (u * Complex.I) - (1 + u * Complex.I - (u : ℂ) ^ 2 / 2)‖ := by ring_nf
    _ ≤ _ := h'
    _ = min (u ^ 2) (|u| ^ 3 / 6) := by norm_num [sq_abs, Nat.factorial]

/-- Comparison of a product of complex numbers in the unit disk with the exponential of the sum
of their deviations from `1`. -/
lemma norm_prod_sub_exp_sum_le {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hz1 : ∀ i ∈ s, ‖z i - 1‖ ≤ 1) :
    ‖∏ i ∈ s, z i - Complex.exp (∑ i ∈ s, (z i - 1))‖ ≤ ∑ i ∈ s, ‖z i - 1‖ ^ 2 := by
  rw [Complex.exp_sum]
  refine (Kallenberg.norm_prod_sub_prod_le_sum_norm_sub s z (fun i ↦ Complex.exp (z i - 1)) hz
    ?_).trans ?_
  · intro i hi
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (z i), hz i hi]
  · apply Finset.sum_le_sum
    intro i hi
    have h := Complex.norm_exp_sub_one_sub_id_le (hz1 i hi)
    calc ‖z i - Complex.exp (z i - 1)‖ = ‖Complex.exp (z i - 1) - 1 - (z i - 1)‖ := by
          rw [← norm_neg]; congr 1; ring
      _ ≤ _ := h

/-- For a triangular array of complex numbers in the unit disk, uniformly close to `1` with
bounded total deviation, the row products are asymptotic to the exponentials of the row sums of
the deviations. -/
lemma tendsto_prod_sub_exp_sum {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (z : (n : ℕ) → ι n → ℂ)
    (hz : ∀ᶠ n in atTop, ∀ j, ‖z n j‖ ≤ 1) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∑ j, ‖z n j - 1‖ ≤ C)
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ‖z n j - 1‖ ≤ δ) :
    Tendsto (fun n ↦ ∏ j, z n j - Complex.exp (∑ j, (z n j - 1))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_zero_of_forall_eventually_le (Eventually.of_forall fun n ↦ norm_nonneg _)
    fun δ hδ ↦ ?_
  have hCpos : 0 < |C| + 1 := by positivity
  set δ' := min 1 (δ / (|C| + 1)) with hδ'
  have hδ'pos : 0 < δ' := lt_min one_pos (div_pos hδ hCpos)
  filter_upwards [hz, hC, hmax δ' hδ'pos] with n hzn hCn hmn
  calc ‖∏ j, z n j - Complex.exp (∑ j, (z n j - 1))‖ ≤ ∑ j, ‖z n j - 1‖ ^ 2 :=
        norm_prod_sub_exp_sum_le _ _ (fun j _ ↦ hzn j)
          (fun j _ ↦ (hmn j).trans (min_le_left _ _))
    _ ≤ ∑ j, δ' * ‖z n j - 1‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hmn j) (norm_nonneg _)
    _ = δ' * ∑ j, ‖z n j - 1‖ := by rw [Finset.mul_sum]
    _ ≤ δ' * (|C| + 1) := by
        apply mul_le_mul_of_nonneg_left _ hδ'pos.le
        linarith [le_abs_self C]
    _ ≤ δ / (|C| + 1) * (|C| + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hCpos.le
    _ = δ := div_mul_cancel₀ _ hCpos.ne'

/-! ### Characteristic functions of centered square-integrable variables -/

section CharFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The characteristic function of the law of a real random variable, as an integral. -/
lemma charFun_map_eq_integral {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    charFun (P.map X) t = ∫ ω, Complex.exp (t * X ω * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]

/-- The imaginary exponentials of a real random variable are integrable. -/
lemma integrable_cexp_mul_I {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω ↦ Complex.exp (t * X ω * Complex.I)) P := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

/-- The real part of the characteristic function is the mean of `cos (t X)`. -/
lemma re_charFun_map_eq_integral_cos {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
  rw [charFun_map_eq_integral hX, ← RCLike.re_eq_complex_re,
    ← integral_re (integrable_cexp_mul_I hX t)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [RCLike.re_eq_complex_re]
  rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

omit [IsProbabilityMeasure P] in
/-- The linear term of the Taylor expansion of a centered variable integrates to `0`. -/
lemma integral_lin_eq_zero {X : Ω → ℝ} (h0 : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    ∫ ω, (t : ℂ) * X ω * Complex.I ∂P = 0 := by
  rw [integral_mul_const, integral_const_mul, integral_complex_ofReal, h0]
  simp

/-- First-order bound: `‖φ(t) - 1‖ ≤ t² E X² / 2` for a centered square-integrable `X`. -/
lemma norm_charFun_map_sub_one_le {X : Ω → ℝ} (hX : Measurable X) (h2 : MemLp X 2 P)
    (h0 : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    ‖charFun (P.map X) t - 1‖ ≤ t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by
  have hint : Integrable X P := h2.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) P := h2.integrable_sq
  have he := integrable_cexp_mul_I (P := P) hX t
  have hlin : Integrable (fun ω ↦ (t : ℂ) * X ω * Complex.I) P :=
    (hint.ofReal.const_mul (t : ℂ)).mul_const _
  have he1 : Integrable (fun ω ↦ Complex.exp (t * X ω * Complex.I) - 1) P :=
    he.sub (integrable_const _)
  have hrem : charFun (P.map X) t - 1 =
      ∫ ω, (Complex.exp (t * X ω * Complex.I) - 1 - t * X ω * Complex.I) ∂P := by
    rw [integral_sub he1 hlin, integral_sub he (integrable_const _),
      integral_lin_eq_zero h0, integral_const, charFun_map_eq_integral hX]
    simp
  rw [hrem]
  calc _ ≤ ∫ ω, t ^ 2 * X ω ^ 2 / 2 ∂P := by
        refine norm_integral_le_of_norm_le ((hint2.const_mul _).div_const _)
          (ae_of_all _ fun ω ↦ ?_)
        have h := norm_cexp_mul_I_sub_one_sub_le (t * X ω)
        push_cast at h
        calc _ ≤ (t * X ω) ^ 2 / 2 := h
          _ = t ^ 2 * X ω ^ 2 / 2 := by ring
    _ = t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 := by rw [integral_div, integral_const_mul]

/-- Second-order bound with a Lindeberg tail: for a centered square-integrable `X` and `ε ≥ 0`,
`‖φ(t) - (1 - t² E X² / 2)‖ ≤ |t|³ ε E X² / 6 + t² E(X²; |X| > ε)`. -/
lemma norm_charFun_map_sub_le_lindeberg {X : Ω → ℝ} (hX : Measurable X) (h2 : MemLp X 2 P)
    (h0 : ∫ ω, X ω ∂P = 0) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖charFun (P.map X) t - ((1 - t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 : ℝ) : ℂ)‖ ≤
      |t| ^ 3 * ε * (∫ ω, X ω ^ 2 ∂P) / 6 +
        t ^ 2 * ∫ ω, {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P := by
  have hint : Integrable X P := h2.integrable one_le_two
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) P := h2.integrable_sq
  have he := integrable_cexp_mul_I (P := P) hX t
  have hlin : Integrable (fun ω ↦ (t : ℂ) * X ω * Complex.I) P :=
    (hint.ofReal.const_mul (t : ℂ)).mul_const _
  have hsq : Integrable (fun ω ↦ (((t ^ 2 * X ω ^ 2 / 2 : ℝ)) : ℂ)) P :=
    ((hint2.const_mul _).div_const _).ofReal
  have hS : MeasurableSet {ω | ε < |X ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  have he1 : Integrable (fun ω ↦ Complex.exp (t * X ω * Complex.I) - 1) P :=
    he.sub (integrable_const _)
  have he2 : Integrable (fun ω ↦ Complex.exp (t * X ω * Complex.I) - 1 - t * X ω * Complex.I) P :=
    he1.sub hlin
  have hrem : charFun (P.map X) t - ((1 - t ^ 2 * (∫ ω, X ω ^ 2 ∂P) / 2 : ℝ) : ℂ) =
      ∫ ω, (Complex.exp (t * X ω * Complex.I) - 1 - t * X ω * Complex.I +
        (((t ^ 2 * X ω ^ 2 / 2 : ℝ)) : ℂ)) ∂P := by
    rw [integral_add he2 hsq, integral_sub he1 hlin, integral_sub he (integrable_const _),
      integral_lin_eq_zero h0, integral_const, integral_complex_ofReal, integral_div,
      integral_const_mul, charFun_map_eq_integral hX]
    simp only [probReal_univ, one_smul, sub_zero]
    generalize ∫ ω, Complex.exp (↑t * ↑(X ω) * Complex.I) ∂P = E
    push_cast
    ring
  have hpt : ∀ ω, ‖Complex.exp (t * X ω * Complex.I) - 1 - t * X ω * Complex.I +
      (((t ^ 2 * X ω ^ 2 / 2 : ℝ)) : ℂ)‖ ≤
      |t| ^ 3 * ε * X ω ^ 2 / 6 + t ^ 2 * {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω := by
    intro ω
    have hb := norm_cexp_mul_I_sub_taylor_two_le (t * X ω)
    have heq : Complex.exp (t * X ω * Complex.I) - 1 - t * X ω * Complex.I +
        (((t ^ 2 * X ω ^ 2 / 2 : ℝ)) : ℂ) = Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I) - 1 -
        ((t * X ω : ℝ) : ℂ) * Complex.I + ((t * X ω : ℝ) : ℂ) ^ 2 / 2 := by
      push_cast; ring
    rw [heq]
    have h3 : 0 ≤ |t| ^ 3 * ε * X ω ^ 2 / 6 := by positivity
    by_cases hω : ε < |X ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ε < |X ω|} from hω)]
      have := hb.trans (min_le_left _ _)
      calc _ ≤ (t * X ω) ^ 2 := this
        _ = t ^ 2 * X ω ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_left h3
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε < |X ω|} from hω), mul_zero, add_zero]
      have hle : |X ω| ≤ ε := not_lt.mp hω
      have := hb.trans (min_le_right _ _)
      calc _ ≤ |t * X ω| ^ 3 / 6 := this
        _ = |t| ^ 3 * (|X ω| * X ω ^ 2) / 6 := by
          rw [abs_mul, mul_pow, ← sq_abs (X ω)]; ring
        _ ≤ |t| ^ 3 * (ε * X ω ^ 2) / 6 := by gcongr
        _ = |t| ^ 3 * ε * X ω ^ 2 / 6 := by ring
  rw [hrem]
  have hb1 : Integrable (fun ω ↦ |t| ^ 3 * ε * X ω ^ 2 / 6) P := (hint2.const_mul _).div_const _
  have hb2 : Integrable (fun ω ↦ t ^ 2 * {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω) P :=
    (hint2.indicator hS).const_mul _
  calc _ ≤ ∫ ω, (|t| ^ 3 * ε * X ω ^ 2 / 6 +
        t ^ 2 * {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω) ∂P :=
        norm_integral_le_of_norm_le (hb1.add hb2) (ae_of_all _ hpt)
    _ = _ := by
        rw [integral_add hb1 hb2, integral_div, integral_const_mul, integral_const_mul]

omit [IsProbabilityMeasure P] in
/-- Nonnegativity of Lindeberg tails. -/
lemma lindebergTail_nonneg (X : Ω → ℝ) (ε : ℝ) :
    0 ≤ ∫ ω, {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P :=
  integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω

/-- The second moment is at most `ε² +` its Lindeberg tail at level `ε`. -/
lemma integral_sq_le_sq_add_tail {X : Ω → ℝ} (hX : Measurable X) (h2 : MemLp X 2 P) (ε : ℝ) :
    ∫ ω, X ω ^ 2 ∂P ≤ ε ^ 2 + ∫ ω, {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P := by
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) P := h2.integrable_sq
  have hS : MeasurableSet {ω | ε < |X ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  have hpt : ∀ ω, X ω ^ 2 ≤ ε ^ 2 + {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω := by
    intro ω
    by_cases h : ε < |X ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ε < |X ω|} from h)]
      nlinarith [sq_nonneg ε]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε < |X ω|} from h), add_zero]
      have h1 : |X ω| ≤ ε := not_lt.mp h
      have h2 : 0 ≤ |X ω| := abs_nonneg _
      nlinarith [sq_abs (X ω)]
  calc ∫ ω, X ω ^ 2 ∂P
      ≤ ∫ ω, (ε ^ 2 + {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω) ∂P :=
        integral_mono hint2 ((integrable_const _).add (hint2.indicator hS)) hpt
    _ = _ := by
        rw [integral_add (integrable_const _) (hint2.indicator hS), integral_const]
        simp

/-- `cos (t X)` is integrable. -/
lemma integrable_cos_mul {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω ↦ Real.cos (t * X ω)) P :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- Feller's inequality: `t²/2 E(X²; |X| > ε) ≤ (t²/2 + 2/ε²) E X² - E(1 - cos (t X))`. -/
lemma feller_integral_le {X : Ω → ℝ} (hX : Measurable X) (h2 : MemLp X 2 P) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    t ^ 2 / 2 * ∫ ω, {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P ≤
      (t ^ 2 / 2 + 2 / ε ^ 2) * ∫ ω, X ω ^ 2 ∂P - ∫ ω, (1 - Real.cos (t * X ω)) ∂P := by
  have hint2 := h2.integrable_sq
  have hS : MeasurableSet {ω | ε < |X ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  have hc : Integrable (fun ω ↦ 1 - Real.cos (t * X ω)) P :=
    (integrable_const _).sub (integrable_cos_mul hX t)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hint2.const_mul (t ^ 2 / 2 + 2 / ε ^ 2)) hc]
  refine integral_mono ((hint2.indicator hS).const_mul _)
    ((hint2.const_mul (t ^ 2 / 2 + 2 / ε ^ 2)).sub hc) fun ω ↦ ?_
  dsimp only
  have hcos1 := Real.one_sub_sq_div_two_le_cos (x := t * X ω)
  have hcos2 := Real.neg_one_le_cos (t * X ω)
  have hε2 : 0 < ε ^ 2 := by positivity
  by_cases h : ε < |X ω|
  · rw [Set.indicator_of_mem (show ω ∈ {ω | ε < |X ω|} from h)]
    have hx2 : ε ^ 2 < X ω ^ 2 := by nlinarith [abs_nonneg (X ω), sq_abs (X ω)]
    have h2' : 2 ≤ 2 / ε ^ 2 * X ω ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε2]; nlinarith
    nlinarith
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε < |X ω|} from h), mul_zero]
    have : 0 ≤ 2 / ε ^ 2 * X ω ^ 2 := by positivity
    nlinarith [mul_pow t (X ω) 2]

end CharFun

/-! ### The Lindeberg theorem for triangular arrays -/

section Lindeberg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The characteristic function of a row sum of independent variables is the product of the
characteristic functions of the terms. -/
lemma charFun_map_rowSum (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t = ∏ j, charFun (P.map (ξ n j)) t := by
  rw [(hind n).charFun_map_fun_sum_eq_prod (fun j ↦ (hξ n j).aemeasurable), Finset.prod_apply]

/-- Under the Lindeberg condition, the second moments of the terms are uniformly small. -/
lemma eventually_forall_integral_sq_le_of_lindeberg (hξ : ∀ n j, Measurable (ξ n j))
    (h2 : ∀ᶠ n in atTop, ∀ j, MemLp (ξ n j) 2 P)
    (hlin : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator
      (fun ω ↦ ξ n j ω ^ 2) ω ∂P) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ δ := by
  intro δ hδ
  set ε := min 1 (δ / 2) with hεdef
  have hεpos : 0 < ε := lt_min one_pos (half_pos hδ)
  have hε2 : ε ^ 2 ≤ δ / 2 := by
    calc ε ^ 2 = ε * ε := sq ε
      _ ≤ 1 * (δ / 2) := mul_le_mul (min_le_left _ _) (min_le_right _ _) hεpos.le zero_le_one
      _ = δ / 2 := one_mul _
  filter_upwards [h2, (hlin ε hεpos).eventually_lt_const (half_pos hδ)] with n hn hLn j
  calc ∫ ω, ξ n j ω ^ 2 ∂P ≤ ε ^ 2 + ∫ ω, {ω | ε < |ξ n j ω|}.indicator
        (fun ω ↦ ξ n j ω ^ 2) ω ∂P := integral_sq_le_sq_add_tail (hξ n j) (hn j) ε
    _ ≤ ε ^ 2 + ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P := by
        gcongr
        exact Finset.single_le_sum
          (f := fun j ↦ ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P)
          (fun j _ ↦ lindebergTail_nonneg _ _) (Finset.mem_univ j)
    _ ≤ δ := by linarith

/-- Uniform smallness and boundedness of `‖φ_{nj}(t) - 1‖` for centered square-integrable arrays
with uniformly small and bounded second moments; with these, products of characteristic
functions are asymptotic to exponentials of sums. -/
lemma tendsto_prod_charFun_sub_exp_sum (hξ : ∀ n j, Measurable (ξ n j))
    (h2 : ∀ᶠ n in atTop, ∀ j, MemLp (ξ n j) 2 P) (h0 : ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ∂P = 0)
    {C : ℝ} (hC : ∀ᶠ n in atTop, ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ C)
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ δ) (t : ℝ) :
    Tendsto (fun n ↦ ∏ j, charFun (P.map (ξ n j)) t -
      Complex.exp (∑ j, (charFun (P.map (ξ n j)) t - 1))) atTop (𝓝 0) := by
  refine tendsto_prod_sub_exp_sum _ (Eventually.of_forall fun n j ↦ norm_charFun_le_one _)
    (C := t ^ 2 * C / 2) ?_ ?_
  · filter_upwards [h2, h0, hC] with n hn2 hn0 hCn
    calc ∑ j, ‖charFun (P.map (ξ n j)) t - 1‖ ≤ ∑ j, t ^ 2 * (∫ ω, ξ n j ω ^ 2 ∂P) / 2 :=
          Finset.sum_le_sum fun j _ ↦ norm_charFun_map_sub_one_le (hξ n j) (hn2 j) (hn0 j) t
      _ = t ^ 2 * (∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) / 2 := by rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ t ^ 2 * C / 2 := by gcongr
  · intro δ hδ
    filter_upwards [h2, h0, hmax (δ / (t ^ 2 + 1)) (by positivity)] with n hn2 hn0 hmn j
    calc ‖charFun (P.map (ξ n j)) t - 1‖ ≤ t ^ 2 * (∫ ω, ξ n j ω ^ 2 ∂P) / 2 :=
          norm_charFun_map_sub_one_le (hξ n j) (hn2 j) (hn0 j) t
      _ ≤ t ^ 2 * (δ / (t ^ 2 + 1)) / 2 := by gcongr; exact hmn j
      _ ≤ δ := by
          rw [mul_div_assoc', div_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg t]

/-- **Lindeberg's theorem** (characteristic-function form): for a triangular array with
independent finite rows of centered square-integrable variables whose second moments sum to
`c` in the limit and which satisfies the Lindeberg condition, the characteristic functions of the
row sums tend to `exp (-c t² / 2)`. -/
theorem tendsto_charFun_rowSum_of_lindeberg (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (h2 : ∀ᶠ n in atTop, ∀ j, MemLp (ξ n j) 2 P) (h0 : ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ∂P = 0)
    {c : ℝ} (hvar : Tendsto (fun n ↦ ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) atTop (𝓝 c))
    (hlin : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator
      (fun ω ↦ ξ n j ω ^ 2) ω ∂P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ))) := by
  simp_rw [charFun_map_rowSum hξ hind]
  have hV : ∀ᶠ n in atTop, ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ |c| + 1 :=
    (hvar.eventually_lt_const (by linarith [le_abs_self c])).mono fun n hn ↦ hn.le
  have hmax := eventually_forall_integral_sq_le_of_lindeberg hξ h2 hlin
  have hprod := tendsto_prod_charFun_sub_exp_sum hξ h2 h0 hV hmax t
  -- the sums of the deviations
  have hsplit : ∀ n, ∑ j, (charFun (P.map (ξ n j)) t - 1) =
      ∑ j, (charFun (P.map (ξ n j)) t - ((1 - t ^ 2 * (∫ ω, ξ n j ω ^ 2 ∂P) / 2 : ℝ) : ℂ)) +
        ((-(t ^ 2 / 2) * ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hsmall : Tendsto (fun n ↦ ∑ j, (charFun (P.map (ξ n j)) t -
      ((1 - t ^ 2 * (∫ ω, ξ n j ω ^ 2 ∂P) / 2 : ℝ) : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_forall_eventually_le (Eventually.of_forall fun n ↦ norm_nonneg _)
      fun δ hδ ↦ ?_
    set K := |t| ^ 3 * (|c| + 1) / 6 + 1 with hK
    have hKpos : 0 < K := by positivity
    set ε := δ / (2 * K) with hεdef
    have hεpos : 0 < ε := by positivity
    have hLε : ∀ᶠ n in atTop, t ^ 2 * ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator
        (fun ω ↦ ξ n j ω ^ 2) ω ∂P < δ / 2 := by
      have := (hlin ε hεpos).const_mul (t ^ 2)
      rw [mul_zero] at this
      exact this.eventually_lt_const (half_pos hδ)
    filter_upwards [h2, h0, hV, hLε] with n hn2 hn0 hVn hLn
    have hsum0 : 0 ≤ ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
    calc ‖∑ j, (charFun (P.map (ξ n j)) t -
          ((1 - t ^ 2 * (∫ ω, ξ n j ω ^ 2 ∂P) / 2 : ℝ) : ℂ))‖
        ≤ ∑ j, ‖charFun (P.map (ξ n j)) t -
          ((1 - t ^ 2 * (∫ ω, ξ n j ω ^ 2 ∂P) / 2 : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (|t| ^ 3 * ε * (∫ ω, ξ n j ω ^ 2 ∂P) / 6 +
          t ^ 2 * ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P) :=
          Finset.sum_le_sum fun j _ ↦
            norm_charFun_map_sub_le_lindeberg (hξ n j) (hn2 j) (hn0 j) t hεpos.le
      _ = |t| ^ 3 * ε * (∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) / 6 +
          t ^ 2 * ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ |t| ^ 3 * ε * (|c| + 1) / 6 + δ / 2 := by
          gcongr
      _ = ε * (|t| ^ 3 * (|c| + 1) / 6) + δ / 2 := by ring
      _ ≤ ε * K + δ / 2 := by gcongr; linarith
      _ = δ := by rw [hεdef]; field_simp; ring
  have hsum : Tendsto (fun n ↦ ∑ j, (charFun (P.map (ξ n j)) t - 1)) atTop
      (𝓝 ((-(t ^ 2 / 2) * c : ℝ) : ℂ)) := by
    have h1 : Tendsto (fun n ↦ ((-(t ^ 2 / 2) * ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P : ℝ) : ℂ)) atTop
        (𝓝 ((-(t ^ 2 / 2) * c : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hvar.const_mul _)
    have := hsmall.add h1
    rw [zero_add] at this
    exact this.congr fun n ↦ (hsplit n).symm
  have hexp := (Complex.continuous_exp.tendsto _).comp hsum
  have := hprod.add hexp
  rw [zero_add] at this
  exact this.congr fun n ↦ by simp

/-- Under uniformly small and bounded second moments, convergence of the characteristic functions
of the row sums to `exp (-c t² / 2)` gives `∑_j E(1 - cos (t ξ_nj)) → c t² / 2`. -/
lemma tendsto_sum_integral_one_sub_cos (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (h2 : ∀ᶠ n in atTop, ∀ j, MemLp (ξ n j) 2 P) (h0 : ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ∂P = 0)
    {c : ℝ} (hvar : Tendsto (fun n ↦ ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) atTop (𝓝 c))
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ δ) (t : ℝ)
    (hchar : Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ)))) :
    Tendsto (fun n ↦ ∑ j, ∫ ω, (1 - Real.cos (t * ξ n j ω)) ∂P) atTop (𝓝 (t ^ 2 / 2 * c)) := by
  simp_rw [charFun_map_rowSum hξ hind] at hchar
  have hV : ∀ᶠ n in atTop, ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ |c| + 1 :=
    (hvar.eventually_lt_const (by linarith [le_abs_self c])).mono fun n hn ↦ hn.le
  have hprod := tendsto_prod_charFun_sub_exp_sum hξ h2 h0 hV hmax t
  have hexp : Tendsto (fun n ↦ Complex.exp (∑ j, (charFun (P.map (ξ n j)) t - 1))) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ))) := by
    have := hchar.sub hprod
    rw [sub_zero] at this
    exact this.congr fun n ↦ by ring
  have hnorm : Tendsto (fun n ↦ Real.exp (∑ j, (charFun (P.map (ξ n j)) t - 1)).re) atTop
      (𝓝 (Real.exp (-(t ^ 2 / 2) * c))) := by
    have := (continuous_norm.tendsto _).comp hexp
    simpa only [Function.comp_def, Complex.norm_exp, Complex.ofReal_re] using this
  have hre : Tendsto (fun n ↦ (∑ j, (charFun (P.map (ξ n j)) t - 1)).re) atTop
      (𝓝 (-(t ^ 2 / 2) * c)) := by
    have := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hnorm
    simpa only [Function.comp_def, Real.log_exp] using this
  have hident : ∀ n, (∑ j, (charFun (P.map (ξ n j)) t - 1)).re =
      -∑ j, ∫ ω, (1 - Real.cos (t * ξ n j ω)) ∂P := by
    intro n
    rw [Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sub_re, Complex.one_re, re_charFun_map_eq_integral_cos (hξ n j),
      integral_sub (integrable_const _) (integrable_cos_mul (hξ n j) t), integral_const]
    simp
  have hlim : Tendsto (fun n ↦ -(∑ j, (charFun (P.map (ξ n j)) t - 1)).re) atTop
      (𝓝 (t ^ 2 / 2 * c)) := by
    have := hre.neg
    rwa [neg_mul, neg_neg] at this
  exact hlim.congr fun n ↦ by rw [hident n, neg_neg]

/-- **Feller's theorem** (necessity of the Lindeberg condition): for a triangular array with
independent finite rows of centered square-integrable variables with uniformly small second
moments summing to `c` in the limit, if the characteristic functions of the row sums tend to
`exp (-c t² / 2)`, then the Lindeberg condition holds. -/
theorem tendsto_lindeberg_of_tendsto_charFun (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (ξ n) P)
    (h2 : ∀ᶠ n in atTop, ∀ j, MemLp (ξ n j) 2 P) (h0 : ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ∂P = 0)
    {c : ℝ} (hvar : Tendsto (fun n ↦ ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) atTop (𝓝 c))
    (hmax : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ δ)
    (hchar : ∀ t : ℝ, Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j, ξ n j ω)) t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ)))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P)
      atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_eventually_le
    (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun j _ ↦ lindebergTail_nonneg _ _)
    fun δ hδ ↦ ?_
  have ha : 0 ≤ 8 * (|c| + 1) / (ε ^ 2 * δ) := by positivity
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 8 * (|c| + 1) / (ε ^ 2 * δ) ≤ t ^ 2 :=
    ⟨8 * (|c| + 1) / (ε ^ 2 * δ) + 1, by linarith, by nlinarith⟩
  have hcos := tendsto_sum_integral_one_sub_cos hξ hind h2 h0 hvar hmax t (hchar t)
  have hR := (hvar.const_mul (t ^ 2 / 2 + 2 / ε ^ 2)).sub hcos
  have hlim : (t ^ 2 / 2 + 2 / ε ^ 2) * c - t ^ 2 / 2 * c < t ^ 2 / 2 * δ := by
    have e1 : (t ^ 2 / 2 + 2 / ε ^ 2) * c - t ^ 2 / 2 * c = 2 * c / ε ^ 2 := by ring
    have hε2 : 0 < ε ^ 2 := by positivity
    have h8 : 8 * (|c| + 1) ≤ t ^ 2 * (ε ^ 2 * δ) := by
      rwa [div_le_iff₀ (by positivity)] at ht2
    rw [e1, div_lt_iff₀ hε2]
    have e2 : t ^ 2 / 2 * δ * ε ^ 2 = t ^ 2 * (ε ^ 2 * δ) / 2 := by ring
    rw [e2]
    linarith [le_abs_self c, abs_nonneg c]
  filter_upwards [h2, hR.eventually_lt_const hlim] with n hn2 hRn
  have key : t ^ 2 / 2 * ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P ≤
      (t ^ 2 / 2 + 2 / ε ^ 2) * (∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) -
        ∑ j, ∫ ω, (1 - Real.cos (t * ξ n j ω)) ∂P := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ feller_integral_le (hξ n j) (hn2 j) t hε
  have ht0 : 0 < t := by linarith
  have hpos : 0 < t ^ 2 / 2 := div_pos (pow_pos ht0 2) two_pos
  exact (lt_of_mul_lt_mul_left (key.trans_lt hRn) hpos.le).le

end Lindeberg

/-! ### The cancelling-pairs array on the fair coin -/

/-- The fair coin on `Bool`. -/
noncomputable def coinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure :=
  isProbabilityMeasure_coin

/-- The cancelling-pairs array: row `n` has the `2 (n + 1)` terms `± r / √(2 (n + 1))`, with
alternating signs and one fair sign `r = ±1` given by the coin. -/
noncomputable def coinArray (n : ℕ) (j : Fin (2 * (n + 1))) (ω : Bool) : ℝ :=
  (-1) ^ (j : ℕ) * (Real.sqrt (2 * (n + 1)))⁻¹ * (if ω then 1 else -1)

lemma coinArray_sq (n : ℕ) (j : Fin (2 * (n + 1))) (ω : Bool) :
    coinArray n j ω ^ 2 = (2 * ((n : ℝ) + 1))⁻¹ := by
  have hs : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hr : (if ω then (1 : ℝ) else -1) ^ 2 = 1 := by cases ω <;> simp
  rw [coinArray, mul_pow, mul_pow, hs, hr, inv_pow, Real.sq_sqrt (by positivity), one_mul,
    mul_one]

/-- The rows of the cancelling-pairs array sum to `0`. -/
lemma sum_coinArray (n : ℕ) (ω : Bool) : ∑ j, coinArray n j ω = 0 := by
  simp only [coinArray]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℝ) ^ i) (2 * (n + 1)), neg_one_geom_sum]
  simp

lemma coinArray_integral (n : ℕ) (j : Fin (2 * (n + 1))) :
    ∫ ω, coinArray n j ω ∂coinMeasure = 0 := by
  rw [coinMeasure, integral_coin]
  simp [coinArray]

lemma coinArray_evariance (n : ℕ) (j : Fin (2 * (n + 1))) :
    evariance (coinArray n j) coinMeasure = ENNReal.ofReal (2 * ((n : ℝ) + 1))⁻¹ := by
  rw [evariance_eq_lintegral_ofReal, coinArray_integral]
  simp only [sub_zero, coinArray_sq, lintegral_const, measure_univ, mul_one]

lemma sum_coinArray_evariance (n : ℕ) :
    ∑ j, evariance (coinArray n j) coinMeasure = 1 := by
  simp only [coinArray_evariance, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma tendsto_coinArray_lindeberg (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |coinArray n j ω|},
      ENNReal.ofReal (coinArray n j ω ^ 2) ∂coinMeasure) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2⁻¹ : ℝ)
    rw [mul_zero] at this
    refine this.congr fun n ↦ ?_
    rw [mul_inv, one_div]
  have hev : ∀ᶠ n : ℕ in atTop, (2 * ((n : ℝ) + 1))⁻¹ < ε ^ 2 :=
    hlim.eventually_lt_const (by positivity)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  symm
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hempty : {ω | ε < |coinArray n j ω|} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    have hω' : ε < |coinArray n j ω| := hω
    have h1 : ε ^ 2 < coinArray n j ω ^ 2 := by
      nlinarith [sq_abs (coinArray n j ω), abs_nonneg (coinArray n j ω)]
    rw [coinArray_sq] at h1
    linarith
  rw [hempty, Measure.restrict_empty, lintegral_zero_measure]

lemma not_tendstoInDistribution_coinArray :
    ¬ TendstoInDistribution (fun n ω ↦ ∑ j, coinArray n j ω) atTop (id : ℝ → ℝ)
      (fun _ ↦ coinMeasure) (gaussianReal 0 1) := by
  intro h
  have h1 := h.tendsto_charFun 1
  simp_rw [sum_coinArray] at h1
  have hconst : charFun (coinMeasure.map (fun _ ↦ (0 : ℝ))) 1 = 1 := by
    rw [Measure.map_const, measure_univ, one_smul, charFun_dirac]
    simp
  rw [hconst, Measure.map_id, charFun_gaussianReal] at h1
  have heq := tendsto_nhds_unique tendsto_const_nhds h1
  have h2 := congrArg (fun z : ℂ ↦ ‖z‖) heq
  norm_num [Complex.norm_exp] at h2
  rw [eq_comm, Real.exp_eq_one_iff] at h2
  norm_num at h2

/-- The properties of the cancelling-pairs array used in the counterexample for Theorem 6.13 without
row independence. -/
lemma coinArray_facts :
    (∀ n j, Measurable (coinArray n j)) ∧ (∀ n j, Integrable (coinArray n j) coinMeasure) ∧
      (∀ n j, ∫ ω, coinArray n j ω ∂coinMeasure = 0) ∧
      Tendsto (fun n ↦ ∑ j, evariance (coinArray n j) coinMeasure) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |coinArray n j ω|},
        ENNReal.ofReal (coinArray n j ω ^ 2) ∂coinMeasure) atTop (𝓝 0)) ∧
      ¬ TendstoInDistribution (fun n ω ↦ ∑ j, coinArray n j ω) atTop (id : ℝ → ℝ)
        (fun _ ↦ coinMeasure) (gaussianReal 0 1) :=
  ⟨fun n j ↦ measurable_of_countable _, fun _ _ ↦ Integrable.of_finite, coinArray_integral,
    by simp only [sum_coinArray_evariance]; exact tendsto_const_nhds,
    tendsto_coinArray_lindeberg, not_tendstoInDistribution_coinArray⟩

/-! ### Theorem 6.13 (Lindeberg–Feller) with extended variances -/

section LindebergFeller

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The extended variance of a centered square-integrable variable is its second moment. -/
lemma evariance_eq_ofReal_integral_sq {X : Ω → ℝ} (h2 : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) :
    evariance X P = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
  rw [evariance_eq_lintegral_ofReal, h0]
  simp only [sub_zero]
  rw [ofReal_integral_eq_lintegral_ofReal h2.integrable_sq (ae_of_all _ fun ω ↦ sq_nonneg (X ω))]

omit [IsProbabilityMeasure P] in
/-- Lindeberg tails as lower integrals and as integrals. -/
lemma setLIntegral_ofReal_sq_eq {X : Ω → ℝ} (hX : Measurable X) (h2 : MemLp X 2 P) (ε : ℝ) :
    ∫⁻ ω in {ω | ε < |X ω|}, ENNReal.ofReal (X ω ^ 2) ∂P =
      ENNReal.ofReal (∫ ω, {ω | ε < |X ω|}.indicator (fun ω ↦ X ω ^ 2) ω ∂P) := by
  have hS : MeasurableSet {ω | ε < |X ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  rw [ofReal_integral_eq_lintegral_ofReal (h2.integrable_sq.indicator hS)
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω),
    ← lintegral_indicator hS]
  congr 1
  funext ω
  by_cases h : ω ∈ {ω | ε < |X ω|}
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- [kallenberg2021], Theorem 6.13, modified statement (independent rows), in the form of
`Kallenberg.lindeberg_feller`. -/
theorem lindeberg_feller_aux {Z : Ω' → ℝ}
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal 0 1) P')
    (hmean : ∀ n j, ∫ ω, ξ n j ω ∂P = 0)
    (hvar : Tendsto (fun n ↦ ∑ j, evariance (ξ n j) P) atTop (𝓝 1)) :
    (TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ∧
        Tendsto (fun n ↦ ⨆ j, evariance (ξ n j) P) atTop (𝓝 0)) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |ξ n j ω|}, ENNReal.ofReal (ξ n j ω ^ 2) ∂P)
          atTop (𝓝 0) := by
  have h2 : ∀ᶠ n in atTop, ∀ j, MemLp (ξ n j) 2 P := by
    filter_upwards [hvar.eventually_lt_const (show (1 : ℝ≥0∞) < 2 by norm_num)] with n hn j
    refine (evariance_lt_top_iff_memLp (hξ n j).aestronglyMeasurable).mp ?_
    calc evariance (ξ n j) P ≤ ∑ j, evariance (ξ n j) P :=
          Finset.single_le_sum (f := fun j ↦ evariance (ξ n j) P) (fun _ _ ↦ by simp)
            (Finset.mem_univ j)
      _ < 2 := hn
      _ < ∞ := by norm_num
  have h0 : ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ∂P = 0 := Eventually.of_forall hmean
  have hev : ∀ᶠ n in atTop, ∑ j, evariance (ξ n j) P =
      ENNReal.ofReal (∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) := by
    filter_upwards [h2] with n hn
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun j _ ↦ evariance_eq_ofReal_integral_sq (hn j) (hmean n j)
  have hvarR : Tendsto (fun n ↦ ∑ j, ∫ ω, ξ n j ω ^ 2 ∂P) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hvar
    rw [ENNReal.toReal_one] at this
    refine this.congr' ?_
    filter_upwards [hev] with n hn
    simp only [Function.comp_apply, hn]
    exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  have hlinIff : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, ∫⁻ ω in {ω | ε < |ξ n j ω|},
      ENNReal.ofReal (ξ n j ω ^ 2) ∂P) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P)
        atTop (𝓝 0) := by
    intro ε hε
    have heq : ∀ᶠ n in atTop, ∑ j, ∫⁻ ω in {ω | ε < |ξ n j ω|}, ENNReal.ofReal (ξ n j ω ^ 2) ∂P =
        ENNReal.ofReal (∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator (fun ω ↦ ξ n j ω ^ 2) ω ∂P) := by
      filter_upwards [h2] with n hn
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ lindebergTail_nonneg _ _)]
      exact Finset.sum_congr rfl fun j _ ↦ setLIntegral_ofReal_sq_eq (hξ n j) (hn j) ε
    constructor
    · intro h
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
      rw [ENNReal.toReal_zero] at this
      refine this.congr' ?_
      filter_upwards [heq] with n hn
      simp only [Function.comp_apply, hn]
      exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ lindebergTail_nonneg _ _)
    · intro h
      have := ENNReal.tendsto_ofReal h
      rw [ENNReal.ofReal_zero] at this
      exact this.congr' (heq.mono fun n hn ↦ hn.symm)
  have hmaxIff : Tendsto (fun n ↦ ⨆ j, evariance (ξ n j) P) atTop (𝓝 0) ↔
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, ∫ ω, ξ n j ω ^ 2 ∂P ≤ δ := by
    constructor
    · intro h δ hδ
      filter_upwards [h2, h.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)] with n hn hlt j
      have := (le_iSup (fun j ↦ evariance (ξ n j) P) j).trans_lt hlt
      rw [evariance_eq_ofReal_integral_sq (hn j) (hmean n j),
        ENNReal.ofReal_lt_ofReal_iff hδ] at this
      exact this.le
    · intro h
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      have hne : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      have hδ : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε one_pos).ne' hne
      filter_upwards [h2, h _ hδ] with n hn hle
      refine iSup_le fun j ↦ ?_
      rw [evariance_eq_ofReal_integral_sq (hn j) (hmean n j)]
      calc ENNReal.ofReal (∫ ω, ξ n j ω ^ 2 ∂P) ≤ ENNReal.ofReal (min ε 1).toReal :=
            ENNReal.ofReal_le_ofReal (hle j)
        _ = min ε 1 := ENNReal.ofReal_toReal hne
        _ ≤ ε := min_le_left _ _
  have hZchar : ∀ t : ℝ, charFun (P'.map Z) t = Complex.exp ((-(t ^ 2 / 2) * 1 : ℝ) : ℂ) := by
    intro t
    rw [hZlaw.map_eq, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  have hsumMeas : ∀ n, AEMeasurable (fun ω ↦ ∑ j, ξ n j ω) P := fun n ↦
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hξ n j).aemeasurable
  rw [hmaxIff]
  constructor
  · rintro ⟨hconv, hmax⟩ ε hε
    rw [hlinIff ε hε]
    refine tendsto_lindeberg_of_tendsto_charFun hξ hind h2 h0 hvarR hmax (fun t ↦ ?_) hε
    rw [← hZchar t]
    exact hconv.tendsto_charFun t
  · intro hlin
    have hlin' : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | ε < |ξ n j ω|}.indicator
        (fun ω ↦ ξ n j ω ^ 2) ω ∂P) atTop (𝓝 0) := fun ε hε ↦ (hlinIff ε hε).mp (hlin ε hε)
    refine ⟨TendstoInDistribution.of_tendsto_charFun hsumMeas hZ.aemeasurable fun t ↦ ?_,
      eventually_forall_integral_sq_le_of_lindeberg hξ h2 hlin'⟩
    rw [hZchar t]
    exact tendsto_charFun_rowSum_of_lindeberg hξ hind h2 h0 hvarR hlin' t

end LindebergFeller

/-! ### Tools for Theorem 6.16: smallness, logarithms of products, symmetrization -/

/-- Zeroth-order bound `‖exp (i u) - 1‖ ≤ min 2 |u|`. -/
lemma norm_cexp_mul_I_sub_one_le (u : ℝ) : ‖Complex.exp (u * Complex.I) - 1‖ ≤ min 2 |u| := by
  have h := Kallenberg.exp_mul_I_taylor_bound u 0
  have hs : ∑ k ∈ Finset.range (0 + 1), ((u : ℂ) * Complex.I) ^ k / ((k.factorial : ℕ) : ℂ) =
      1 := by simp
  have h' : ‖Complex.exp (u * Complex.I) - 1‖ ≤ min (2 * |u| ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ))
      (|u| ^ (0 + 1) / (((0 + 1).factorial : ℕ) : ℝ)) := by
    rw [← hs]
    exact h
  calc _ ≤ _ := h'
    _ = min 2 |u| := by norm_num [Nat.factorial]

/-- `1 - ‖z‖² ≤ 2 ‖1 - z‖`. -/
lemma one_sub_norm_sq_le (z : ℂ) : 1 - ‖z‖ ^ 2 ≤ 2 * ‖1 - z‖ := by
  have h1 : 1 - ‖z‖ ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rwa [norm_one] at this
  nlinarith [norm_nonneg z, sq_nonneg (1 - ‖z‖)]

/-- A sum of deviations from `1` is bounded by minus the logarithm of the product. -/
lemma sum_one_sub_le_neg_log_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) : ∑ i ∈ s, (1 - a i) ≤ -Real.log (∏ i ∈ s, a i) := by
  rw [Real.log_prod (fun i hi ↦ (ha i hi).ne'), ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by linarith [Real.log_le_sub_one_of_pos (ha i hi)]

/-- Minus the logarithm of a product of numbers in `[q, 1]` is at most `∑ (1 - a) / q`. -/
lemma neg_log_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hq1 : ∀ i ∈ s, q ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    -Real.log (∏ i ∈ s, a i) ≤ ∑ i ∈ s, (1 - a i) / q := by
  have ha : ∀ i ∈ s, 0 < a i := fun i hi ↦ hq.trans_le (hq1 i hi)
  rw [Real.log_prod (fun i hi ↦ (ha i hi).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have h1 : -Real.log (a i) ≤ (a i)⁻¹ - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr (ha i hi))
    rwa [Real.log_inv] at this
  have e : (a i)⁻¹ - 1 = (1 - a i) / a i := by field_simp [(ha i hi).ne']
  calc -Real.log (a i) ≤ (a i)⁻¹ - 1 := h1
    _ = (1 - a i) / a i := e
    _ ≤ (1 - a i) / q := div_le_div_of_nonneg_left (by linarith [ha1 i hi]) hq (hq1 i hi)

/-- If the row products of an array in `(-∞, 1]` that is uniformly close to `1` tend to `L > 0`,
then the row sums of the deviations from `1` tend to `-log L`. -/
lemma tendsto_sum_one_sub_of_tendsto_prod {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (a : (n : ℕ) → ι n → ℝ) (ha1 : ∀ n j, a n j ≤ 1)
    (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, 1 - a n j ≤ δ)
    {L : ℝ} (hL : 0 < L) (hprod : Tendsto (fun n ↦ ∏ j, a n j) atTop (𝓝 L)) :
    Tendsto (fun n ↦ ∑ j, (1 - a n j)) atTop (𝓝 (-Real.log L)) := by
  have hM : Tendsto (fun n ↦ -Real.log (∏ j, a n j)) atTop (𝓝 (-Real.log L)) :=
    ((Real.continuousAt_log hL.ne').tendsto.comp hprod).neg
  have hdiff : Tendsto (fun n ↦ -Real.log (∏ j, a n j) - ∑ j, (1 - a n j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_forall_eventually_le (Eventually.of_forall fun n ↦ norm_nonneg _)
      fun η hη ↦ ?_
    have hK : 0 < |Real.log L| + 1 := by positivity
    set δ := min (1 / 2) (η / (|Real.log L| + 1)) with hδdef
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη hK)
    have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
    have hδη : δ ≤ η / (|Real.log L| + 1) := min_le_right _ _
    filter_upwards [hsmall δ hδ, hM.eventually_lt_const
      (show -Real.log L < |Real.log L| + 1 by linarith [neg_le_abs (Real.log L)])] with n hn hMn
    have hpos : ∀ j, 0 < a n j := fun j ↦ by linarith [hn j]
    have h1 := sum_one_sub_le_neg_log_prod Finset.univ (a n) (fun j _ ↦ hpos j)
    have h2 := neg_log_prod_le Finset.univ (a n) (q := 1 - δ) (by linarith)
      (fun j _ ↦ by linarith [hn j]) (fun j _ ↦ ha1 n j)
    rw [← Finset.sum_div, le_div_iff₀ (by linarith)] at h2
    have hS0 : 0 ≤ ∑ j, (1 - a n j) := Finset.sum_nonneg fun j _ ↦ by linarith [ha1 n j]
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hM0 : 0 ≤ -Real.log (∏ j, a n j) := hS0.trans h1
    calc -Real.log (∏ j, a n j) - ∑ j, (1 - a n j) ≤ δ * (-Real.log (∏ j, a n j)) := by
          nlinarith
      _ ≤ (η / (|Real.log L| + 1)) * (|Real.log L| + 1) :=
          mul_le_mul hδη hMn.le hM0 (div_pos hη hK).le
      _ = η := div_mul_cancel₀ _ hK.ne'
  have := hM.sub hdiff
  rw [sub_zero] at this
  exact this.congr fun n ↦ by ring

/-- Dominated convergence for interval integrals of continuous functions with a uniform bound. -/
lemma tendsto_intervalIntegral_of_bound {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b C : ℝ}
    (hF : ∀ n, Continuous (F n)) (hbound : ∀ᶠ n in atTop, ∀ t ∈ Set.uIcc a b, |F n t| ≤ C)
    (hlim : ∀ t, Tendsto (fun n ↦ F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n ↦ ∫ t in a..b, F n t) atTop (𝓝 (∫ t in a..b, f t)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Eventually.of_forall fun n ↦ (hF n).aestronglyMeasurable) ?_ intervalIntegrable_const
    (ae_of_all _ fun t _ ↦ hlim t)
  filter_upwards [hbound] with n hn
  exact ae_of_all _ fun t ht ↦ by
    rw [Real.norm_eq_abs]
    exact hn t (Set.uIoc_subset_uIcc ht)

/-- `3 u - 4 sin u + sin u cos u` is nondecreasing (its derivative is `2 (1 - cos u)²`). -/
lemma monotone_sinc_aux :
    Monotone (fun u : ℝ ↦ 3 * u - 4 * Real.sin u + Real.sin u * Real.cos u) := by
  have hd : ∀ x, HasDerivAt (fun u : ℝ ↦ 3 * u - 4 * Real.sin u + Real.sin u * Real.cos u)
      (3 * 1 - 4 * Real.cos x + (Real.cos x * Real.cos x + Real.sin x * -Real.sin x)) x := by
    intro x
    exact (((hasDerivAt_id' x).const_mul 3).sub ((Real.hasDerivAt_sin x).const_mul 4)).add
      ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x))
  refine monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
  rw [(hd x).deriv]
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (1 - Real.cos x)]

/-- The kernel `3 - 4 sinc u + sinc (2u)` is nonnegative. -/
lemma sinc_comb_nonneg (u : ℝ) : 0 ≤ 3 - 4 * Real.sinc u + Real.sinc (2 * u) := by
  wlog hu : 0 ≤ u generalizing u
  · have := this (-u) (by linarith)
    rwa [Real.sinc_neg, mul_neg, Real.sinc_neg] at this
  rcases hu.eq_or_lt with rfl | hu
  · norm_num [Real.sinc_zero]
  · have h0 := monotone_sinc_aux hu.le
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, sub_zero, zero_mul, add_zero] at h0
    rw [Real.sinc_of_ne_zero hu.ne', Real.sinc_of_ne_zero (by positivity), Real.sin_two_mul]
    have e : 3 - 4 * (Real.sin u / u) + 2 * Real.sin u * Real.cos u / (2 * u) =
        (3 * u - 4 * Real.sin u + Real.sin u * Real.cos u) / u := by
      field_simp
    rw [e]
    exact div_nonneg h0 hu.le

/-- `|sinc u| ≤ 1 / |u|`. -/
lemma abs_sinc_le_inv_abs {u : ℝ} (hu : u ≠ 0) : |Real.sinc u| ≤ |u|⁻¹ := by
  rw [Real.sinc_of_ne_zero hu, abs_div, div_eq_mul_inv]
  calc |Real.sin u| * |u|⁻¹ ≤ 1 * |u|⁻¹ := by
        gcongr
        exact Real.abs_sin_le_one u
    _ = |u|⁻¹ := one_mul _

/-- The kernel `3 - 4 sinc u + sinc (2u)` is at least `2` for `|u| ≥ 10`. -/
lemma two_le_sinc_comb {u : ℝ} (hu : 10 ≤ |u|) : 2 ≤ 3 - 4 * Real.sinc u + Real.sinc (2 * u) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    linarith
  have h1 := abs_sinc_le_inv_abs hu0
  have h2 := abs_sinc_le_inv_abs (mul_ne_zero two_ne_zero hu0)
  rw [abs_mul, abs_two] at h2
  have hupos : 0 < |u| := by linarith
  have hi1 : |u|⁻¹ ≤ 1 / 10 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hupos (by norm_num)]
    linarith
  have hi2 : (2 * |u|)⁻¹ ≤ 1 / 20 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

/-- Convergence of all imaginary exponentials `exp (i t B_n)` forces convergence of `B_n`. -/
lemma tendsto_of_tendsto_cexp {B : ℕ → ℝ} {b : ℝ}
    (h : ∀ t : ℝ, Tendsto (fun n ↦ Complex.exp (t * B n * Complex.I)) atTop
      (𝓝 (Complex.exp (t * b * Complex.I)))) : Tendsto B atTop (𝓝 b) := by
  have e : ∀ x t : ℝ, charFun (Measure.dirac x) t = Complex.exp (t * x * Complex.I) := by
    intro x t
    rw [charFun_dirac, RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
  have h1 : Tendsto (fun n ↦ diracProba (B n)) atTop (𝓝 (diracProba b)) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
    simp only [diracProba, ProbabilityMeasure.coe_mk, e]
    exact h t
  have h2 : Tendsto diracProba (map B atTop) (𝓝 (diracProba b)) := tendsto_map'_iff.mpr h1
  exact tendsto_map'_iff.mp ((tendsto_diracProba_iff_tendsto (map B atTop)).mp h2)

section Symm

/-- The symmetrization of a law on `ℝ`: the law of `X - X'` for independent copies `X, X'`. -/
noncomputable def symmLaw (μ : Measure ℝ) : Measure ℝ := (μ.prod μ).map (fun p ↦ p.1 - p.2)

instance isProbabilityMeasure_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmLaw μ) := by
  unfold symmLaw
  infer_instance

/-- The characteristic function of the symmetrization is `‖φ‖²`. -/
lemma charFun_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (symmLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : charFun (symmLaw μ) t = charFun μ t * charFun μ (-t) := by
    rw [symmLaw, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      charFun_apply_real, charFun_apply_real, ← integral_prod_mul]
    congr 1
    funext p
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, charFun_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Bounded continuous functions are integrable against finite measures on `ℝ`. -/
lemma integrable_cos_mul_real (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x ↦ Real.cos (t * x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma integrable_sinc_mul_real (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun x ↦ Real.sinc (r * x)) μ :=
  Integrable.of_bound ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).measurable
    |>.aestronglyMeasurable) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one _)

/-- `‖φ(t)‖²` is the mean of `cos (t x)` under the symmetrization. -/
lemma norm_charFun_sq_eq_integral_cos (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ‖charFun μ t‖ ^ 2 = ∫ x, Real.cos (t * x) ∂(symmLaw μ) := by
  have h := re_charFun_map_eq_integral_cos (P := symmLaw μ) (X := fun x ↦ x) measurable_id t
  rwa [Measure.map_id', charFun_symmLaw, Complex.ofReal_re] at h

lemma one_sub_norm_charFun_sq_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    1 - ‖charFun μ t‖ ^ 2 = ∫ x, (1 - Real.cos (t * x)) ∂(symmLaw μ) := by
  rw [norm_charFun_sq_eq_integral_cos,
    integral_sub (integrable_const _) (integrable_cos_mul_real _ t), integral_const]
  simp

/-- Averaging `1 - ‖φ‖²` over `[-r, r]` gives the mean of `1 - sinc (r x)` under the
symmetrization. -/
lemma integral_one_sub_norm_charFun_sq (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) :
    ∫ t in -r..r, (1 - ‖charFun μ t‖ ^ 2) =
      2 * r * ∫ x, (1 - Real.sinc (r * x)) ∂(symmLaw μ) := by
  have h := integral_charFun_Icc (μ := symmLaw μ) hr
  simp_rw [charFun_symmLaw] at h
  rw [intervalIntegral.integral_ofReal] at h
  have h' : ∫ t in -r..r, ‖charFun μ t‖ ^ 2 = 2 * r * ∫ x, Real.sinc (r * x) ∂(symmLaw μ) := by
    exact_mod_cast h
  have hc : Continuous fun t ↦ ‖charFun μ t‖ ^ 2 := (continuous_charFun.norm).pow 2
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), h',
    integral_sub (integrable_const _) (integrable_sinc_mul_real _ r), integral_const]
  simp
  ring

/-- The second moment of the symmetrization is twice the variance. -/
lemma integral_sq_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x ↦ x) μ) (h2 : Integrable (fun x ↦ x ^ 2) μ) :
    ∫ x, x ^ 2 ∂(symmLaw μ) = 2 * (∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2) := by
  rw [symmLaw, integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ p : ℝ × ℝ, (p.1 - p.2) ^ 2 = (p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2) := by
    intro p; ring
  simp_rw [e]
  have i1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (μ.prod μ) := h2.comp_fst μ
  have i2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (μ.prod μ) := h2.comp_snd μ
  have i3 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := h1.mul_prod h1
  have j1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ x, x ^ 2 ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := μ) (fun x : ℝ ↦ x ^ 2)
  have j2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ x, x ^ 2 ∂μ := by
    simpa using integral_fun_snd (μ := μ) (ν := μ) (fun x : ℝ ↦ x ^ 2)
  have j3 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.prod μ) = (∫ x, x ∂μ) * ∫ x, x ∂μ :=
    integral_prod_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x)
  have i12 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (μ.prod μ) := i1.add i2
  have i3' : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (μ.prod μ) := i3.const_mul 2
  rw [integral_sub i12 i3', integral_add i1 i2, integral_const_mul, j1, j2, j3]
  ring

/-- Quantitative comparison of `1 - ‖φ(t)‖²` with `t²` times the variance for laws carried by
`[-1, 1]` and `|t| ≤ 1/2`. -/
lemma one_sub_norm_charFun_sq_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, |x| ≤ 1) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    t ^ 2 * (1 - 5 * t ^ 2 / 12) * (∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2) ≤
        1 - ‖charFun μ t‖ ^ 2 ∧
      1 - ‖charFun μ t‖ ^ 2 ≤ t ^ 2 * (∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2) := by
  have hb1 : Integrable (fun x ↦ x) μ :=
    Integrable.of_bound (by fun_prop) 1 (hμ.mono fun x hx ↦ by rwa [Real.norm_eq_abs])
  have hb2 : Integrable (fun x ↦ x ^ 2) μ :=
    Integrable.of_bound (by fun_prop) 1 (hμ.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow]; nlinarith [abs_nonneg x])
  have hsq := integral_sq_symmLaw μ hb1 hb2
  have hsupp : ∀ᵐ x ∂(symmLaw μ), |x| ≤ 2 := by
    rw [symmLaw, ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
    have hf : ∀ᵐ p ∂(μ.prod μ), |p.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hμ
    have hs : ∀ᵐ p ∂(μ.prod μ), |p.2| ≤ 1 := Measure.quasiMeasurePreserving_snd.ae hμ
    filter_upwards [hf, hs] with p h1 h2
    calc |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hs2 : Integrable (fun x ↦ x ^ 2) (symmLaw μ) :=
    Integrable.of_bound (by fun_prop) 4 (hsupp.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow]; nlinarith [abs_nonneg x])
  rw [one_sub_norm_charFun_sq_eq]
  have hc : Integrable (fun x ↦ 1 - Real.cos (t * x)) (symmLaw μ) :=
    (integrable_const _).sub (integrable_cos_mul_real _ t)
  constructor
  · have hle : ∀ᵐ x ∂(symmLaw μ), t ^ 2 * (1 / 2 - 5 * t ^ 2 / 24) * x ^ 2 ≤
        1 - Real.cos (t * x) := by
      filter_upwards [hsupp] with x hx
      have htx : |t * x| ≤ 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg t, abs_nonneg x]
      have hcb := Real.cos_bound htx
      have h4 : |t * x| ^ 4 ≤ t ^ 4 * 4 * x ^ 2 := by
        have ha : |t| ^ 4 = t ^ 4 := by
          calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
            _ = (t ^ 2) ^ 2 := by rw [sq_abs]
            _ = t ^ 4 := by ring
        have hb : |x| ^ 4 = (x ^ 2) ^ 2 := by
          calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
            _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        have hx2 : x ^ 2 ≤ 4 := by nlinarith [sq_abs x, abs_nonneg x]
        rw [abs_mul, mul_pow, ha, hb]
        have : (x ^ 2) ^ 2 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg x]
        calc t ^ 4 * (x ^ 2) ^ 2 ≤ t ^ 4 * (4 * x ^ 2) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = t ^ 4 * 4 * x ^ 2 := by ring
      have := (abs_le.mp hcb).2
      nlinarith [mul_pow t x 2]
    calc t ^ 2 * (1 - 5 * t ^ 2 / 12) * (∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2)
        = ∫ x, t ^ 2 * (1 / 2 - 5 * t ^ 2 / 24) * x ^ 2 ∂(symmLaw μ) := by
          rw [integral_const_mul, hsq]; ring
      _ ≤ _ := integral_mono_ae (hs2.const_mul _) hc hle
  · have hle : ∀ x, 1 - Real.cos (t * x) ≤ t ^ 2 / 2 * x ^ 2 := by
      intro x
      have := Real.one_sub_sq_div_two_le_cos (x := t * x)
      nlinarith [mul_pow t x 2]
    calc ∫ x, (1 - Real.cos (t * x)) ∂(symmLaw μ) ≤ ∫ x, t ^ 2 / 2 * x ^ 2 ∂(symmLaw μ) :=
          integral_mono hc (hs2.const_mul _) hle
      _ = t ^ 2 * (∫ x, x ^ 2 ∂μ - (∫ x, x ∂μ) ^ 2) := by
          rw [integral_const_mul, hsq]; ring

/-- The kernel identity: the mean of `3 - 4 sinc (r x) + sinc (2 r x)` under the symmetrization is
a combination of averages of `1 - ‖φ‖²` over `[-r, r]` and `[-2r, 2r]`. -/
lemma integral_sinc_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) :
    ∫ x, (3 - 4 * Real.sinc (r * x) + Real.sinc (2 * r * x)) ∂(symmLaw μ) =
      2 / r * (∫ t in -r..r, (1 - ‖charFun μ t‖ ^ 2)) -
        1 / (4 * r) * ∫ t in -(2 * r)..(2 * r), (1 - ‖charFun μ t‖ ^ 2) := by
  rw [integral_one_sub_norm_charFun_sq μ hr, integral_one_sub_norm_charFun_sq μ (by positivity)]
  have e : ∀ x, 3 - 4 * Real.sinc (r * x) + Real.sinc (2 * r * x) =
      4 * (1 - Real.sinc (r * x)) - (1 - Real.sinc (2 * r * x)) := fun x ↦ by ring
  simp_rw [e]
  have i1 : Integrable (fun x ↦ 1 - Real.sinc (r * x)) (symmLaw μ) :=
    (integrable_const _).sub (integrable_sinc_mul_real _ r)
  have i2 : Integrable (fun x ↦ 1 - Real.sinc (2 * r * x)) (symmLaw μ) :=
    (integrable_const _).sub (integrable_sinc_mul_real _ (2 * r))
  have i1' : Integrable (fun x ↦ 4 * (1 - Real.sinc (r * x))) (symmLaw μ) := i1.const_mul 4
  rw [integral_sub i1' i2, integral_const_mul]
  field_simp
  ring

end Symm

/-! ### Arrays: smallness, symmetrization and truncation -/

section Arrays

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)]

/-- `‖1 - φ(t)‖ ≤ 2 P{|X| > δ} + |t| δ`. -/
lemma norm_one_sub_charFun_map_le {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖1 - charFun (P.map X) t‖ ≤ 2 * P.real {ω | δ < |X ω|} + |t| * δ := by
  have he := integrable_cexp_mul_I (P := P) hX t
  have hS : MeasurableSet {ω | δ < |X ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  have hrep : 1 - charFun (P.map X) t = ∫ ω, (1 - Complex.exp (t * X ω * Complex.I)) ∂P := by
    rw [integral_sub (integrable_const _) he, integral_const, charFun_map_eq_integral hX]
    simp
  have hi : Integrable (fun ω ↦ 2 * {ω | δ < |X ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    ((integrable_const _).indicator hS).const_mul 2
  have hb : Integrable (fun ω ↦ 2 * {ω | δ < |X ω|}.indicator (fun _ ↦ (1 : ℝ)) ω + |t| * δ) P :=
    hi.add (integrable_const _)
  rw [hrep]
  calc _ ≤ ∫ ω, (2 * {ω | δ < |X ω|}.indicator (fun _ ↦ (1 : ℝ)) ω + |t| * δ) ∂P := by
        refine norm_integral_le_of_norm_le hb (ae_of_all _ fun ω ↦ ?_)
        have h0 := norm_cexp_mul_I_sub_one_le (t * X ω)
        rw [norm_sub_rev]
        push_cast at h0
        by_cases hω : δ < |X ω|
        · rw [Set.indicator_of_mem (show ω ∈ {ω | δ < |X ω|} from hω)]
          have := h0.trans (min_le_left _ _)
          nlinarith [abs_nonneg t, hδ]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | δ < |X ω|} from hω), mul_zero, zero_add]
          have := h0.trans (min_le_right _ _)
          rw [abs_mul] at this
          have hle : |X ω| ≤ δ := not_lt.mp hω
          nlinarith [abs_nonneg t, abs_nonneg (X ω)]
    _ = 2 * P.real {ω | δ < |X ω|} + |t| * δ := by
        rw [integral_add hi (integrable_const _), integral_const_mul,
          integral_indicator_const _ hS, integral_const]
        simp

omit [∀ n, Fintype (ι n)] in
/-- Uniform smallness in probability gives uniform smallness of `1 - ‖φ_{nj}(t)‖²`. -/
lemma eventually_one_sub_norm_charFun_sq_le {X : (n : ℕ) → ι n → Ω → ℝ}
    (hX : ∀ n j, Measurable (X n j))
    (hsmall : ∀ δ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ j, P.real {ω | δ < |X n j ω|} ≤ η) (t : ℝ) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ j, 1 - ‖charFun (P.map (X n j)) t‖ ^ 2 ≤ η := by
  intro η hη
  have hδ : 0 < η / (4 * (|t| + 1)) := by positivity
  filter_upwards [hsmall _ hδ (η / 8) (by positivity)] with n hn j
  have h1 := one_sub_norm_sq_le (charFun (P.map (X n j)) t)
  have h2 := norm_one_sub_charFun_map_le (P := P) (hX n j) t hδ.le
  have h3 : |t| * (η / (4 * (|t| + 1))) ≤ η / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg t]
  nlinarith [hn j]

omit [IsProbabilityMeasure P] in
/-- Products of `‖φ_{nj}‖²` over a row. -/
lemma prod_norm_charFun_sq {X : (n : ℕ) → ι n → Ω → ℝ} (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (X n) P) (n : ℕ) (t : ℝ) :
    ∏ j, ‖charFun (P.map (X n j)) t‖ ^ 2 = ‖charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t‖ ^ 2 := by
  rw [charFun_map_rowSum hX hind, norm_prod, Finset.prod_pow]

/-- Row sums of `1 - ‖φ_{nj}(t)‖²` converge to `-log ‖Φ(t)‖²`. -/
lemma tendsto_sum_one_sub_norm_charFun_sq {X : (n : ℕ) → ι n → Ω → ℝ}
    (hX : ∀ n j, Measurable (X n j)) (hind : ∀ n, iIndepFun (X n) P)
    (hsmall : ∀ δ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ j, P.real {ω | δ < |X n j ω|} ≤ η)
    {Φ : ℝ → ℂ}
    (hconv : ∀ t, Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t) atTop (𝓝 (Φ t)))
    (hΦ : ∀ t, 0 < ‖Φ t‖) (t : ℝ) :
    Tendsto (fun n ↦ ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)) atTop
      (𝓝 (-Real.log (‖Φ t‖ ^ 2))) := by
  refine tendsto_sum_one_sub_of_tendsto_prod (fun n j ↦ ‖charFun (P.map (X n j)) t‖ ^ 2)
    (fun n j ↦ pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
    (eventually_one_sub_norm_charFun_sq_le hX hsmall t) (pow_pos (hΦ t) 2) ?_
  simp_rw [prod_norm_charFun_sq hX hind]
  exact ((continuous_norm.tendsto _).comp (hconv t)).pow 2

omit [IsProbabilityMeasure P] in
/-- A uniform lower bound on `|Φ_n|` on a set bounds the row sums of `1 - ‖φ_{nj}‖²` there. -/
lemma eventually_sum_one_sub_norm_charFun_sq_le {X : (n : ℕ) → ι n → Ω → ℝ}
    (hX : ∀ n j, Measurable (X n j)) (hind : ∀ n, iIndepFun (X n) P) {Φ : ℝ → ℂ} {s : Set ℝ}
    (hunif : TendstoUniformlyOn (fun n t ↦ charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t) Φ atTop s)
    {m : ℝ} (hm : 0 < m) (hΦm : ∀ t ∈ s, m ≤ ‖Φ t‖) :
    ∀ᶠ n in atTop, ∀ t ∈ s, ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2) ≤
      -Real.log ((m / 2) ^ 2) := by
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  filter_upwards [hunif (m / 2) (half_pos hm)] with n hn t ht
  have hd := hn t ht
  rw [dist_eq_norm] at hd
  have hlow : m / 2 ≤ ‖charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t‖ := by
    have := norm_sub_norm_le (Φ t) (charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t)
    linarith [hΦm t ht]
  have hprod := prod_norm_charFun_sq hX hind n t
  have hΦn : 0 < ‖charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t‖ ^ 2 :=
    pow_pos ((half_pos hm).trans_le hlow) 2
  have hpos : ∀ j ∈ Finset.univ, 0 < ‖charFun (P.map (X n j)) t‖ ^ 2 := by
    intro j _
    by_contra hcon
    have h0 : ‖charFun (P.map (X n j)) t‖ ^ 2 = 0 := le_antisymm (not_lt.mp hcon) (sq_nonneg _)
    have : ∏ j, ‖charFun (P.map (X n j)) t‖ ^ 2 = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [hprod] at this
    linarith
  calc ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)
      ≤ -Real.log (∏ j, ‖charFun (P.map (X n j)) t‖ ^ 2) :=
        sum_one_sub_le_neg_log_prod _ _ hpos
    _ = -Real.log (‖charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t‖ ^ 2) := by rw [hprod]
    _ ≤ -Real.log ((m / 2) ^ 2) := by
        have := Real.log_le_log (by positivity) (pow_le_pow_left₀ (by positivity) hlow 2)
        linarith

omit [IsProbabilityMeasure P] in
/-- A lower bound `q ≤ |Φ_n(t)|` bounds the row sum of `1 - ‖φ_{nj}(t)‖²` by `-log q²`. -/
lemma sum_one_sub_norm_charFun_sq_le_of_le {X : (n : ℕ) → ι n → Ω → ℝ}
    (hX : ∀ n j, Measurable (X n j)) (hind : ∀ n, iIndepFun (X n) P) {q : ℝ} (hq : 0 < q)
    (n : ℕ) (t : ℝ) (h : q ≤ ‖charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t‖) :
    ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2) ≤ -Real.log (q ^ 2) := by
  have hprod := prod_norm_charFun_sq hX hind n t
  have hΦn : 0 < ‖charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t‖ ^ 2 := pow_pos (hq.trans_le h) 2
  have hpos : ∀ j ∈ Finset.univ, 0 < ‖charFun (P.map (X n j)) t‖ ^ 2 := by
    intro j _
    by_contra hcon
    have h0 : ‖charFun (P.map (X n j)) t‖ ^ 2 = 0 := le_antisymm (not_lt.mp hcon) (sq_nonneg _)
    have : ∏ j, ‖charFun (P.map (X n j)) t‖ ^ 2 = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [hprod] at this
    linarith
  calc ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)
      ≤ -Real.log (∏ j, ‖charFun (P.map (X n j)) t‖ ^ 2) :=
        sum_one_sub_le_neg_log_prod _ _ hpos
    _ = -Real.log (‖charFun (P.map (fun ω ↦ ∑ j, X n j ω)) t‖ ^ 2) := by rw [hprod]
    _ ≤ -Real.log (q ^ 2) := by
        have := Real.log_le_log (by positivity) (pow_le_pow_left₀ hq.le h 2)
        linarith

/-- Convergence in distribution on `ℝ` gives locally uniform convergence of the characteristic
functions. -/
lemma tendstoUniformlyOn_charFun_of_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution Y atTop Z (fun _ ↦ P) P') {s : Set ℝ}
    (hs : Bornology.IsBounded s) :
    TendstoUniformlyOn (fun n t ↦ charFun (P.map (Y n)) t) (charFun (P'.map Z)) atTop s := by
  have hpoint : ∀ t, Tendsto (fun n ↦ charFun (P.map (Y n)) t) atTop
      (𝓝 (charFun (P'.map Z) t)) := h.tendsto_charFun
  have htight : IsTightMeasureSet (Set.range fun n ↦ P.map (Y n)) :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hpoint
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (Y n), inferInstance⟩
  have heq := MeasureTheory.uniformEquicontinuous_charFun_of_isTightMeasureSet μ htight
  exact tendstoUniformlyOn_of_equicontinuousOn_of_isBounded hs isClosed_univ
    (Set.subset_univ s) (heq.equicontinuous.equicontinuousOn _) (fun x _ ↦ hpoint x)

/-- **Removal of the Gaussian part.** For a triangular array with independent rows, uniformly
small in probability, whose row sums converge in distribution to `N(b, c)`: the row sums of
`1 - ‖φ_{nj}(t)‖²` tend to `c t²`, and the row sums of the tails of the symmetrized laws tend to
`0`. -/
theorem tendsto_sum_symmLaw_tail {X : (n : ℕ) → ι n → Ω → ℝ} (hX : ∀ n j, Measurable (X n j))
    (hind : ∀ n, iIndepFun (X n) P)
    (hsmall : ∀ δ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ j, P.real {ω | δ < |X n j ω|} ≤ η)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {b : ℝ} {c : ℝ≥0} (hZlaw : HasLaw Z (gaussianReal b c) P')
    (hconv : TendstoInDistribution (fun n ω ↦ ∑ j, X n j ω) atTop Z (fun _ ↦ P) P') :
    (∀ t, Tendsto (fun n ↦ ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)) atTop
      (𝓝 ((c : ℝ) * t ^ 2))) ∧
    ∀ ε > 0, Tendsto (fun n ↦ ∑ j, (symmLaw (P.map (X n j))).real {x | ε ≤ |x|}) atTop
      (𝓝 0) := by
  have hΦ : ∀ t, charFun (P'.map Z) t = Complex.exp (t * b * Complex.I - c * t ^ 2 / 2) := by
    intro t
    rw [hZlaw.map_eq, charFun_gaussianReal]
  have hΦnorm : ∀ t, ‖charFun (P'.map Z) t‖ = Real.exp (-((c : ℝ) * t ^ 2 / 2)) := by
    intro t
    rw [hΦ, Complex.norm_exp]
    congr 1
    rw [show (↑t * ↑b * Complex.I - ↑(c : ℝ) * ↑t ^ 2 / 2 : ℂ) =
      ((-((c : ℝ) * t ^ 2 / 2) : ℝ) : ℂ) + ((t * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero]
  have hpt : ∀ t, Tendsto (fun n ↦ ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)) atTop
      (𝓝 ((c : ℝ) * t ^ 2)) := by
    intro t
    have h := tendsto_sum_one_sub_norm_charFun_sq hX hind hsmall (Φ := charFun (P'.map Z))
      hconv.tendsto_charFun (fun t ↦ by rw [hΦnorm]; exact Real.exp_pos _) t
    rw [hΦnorm, Real.log_pow, Real.log_exp] at h
    convert h using 2
    push_cast
    ring
  refine ⟨hpt, fun ε hε ↦ ?_⟩
  have hr0 : 0 < 10 / ε := by positivity
  set r : ℝ := 10 / ε with hr
  have hR0 : 0 < 2 * r := by positivity
  have hunif := tendstoUniformlyOn_charFun_of_tendstoInDistribution hconv
    (s := Set.Icc (-(2 * r)) (2 * r)) (Metric.isBounded_Icc _ _)
  have hm0 : 0 < Real.exp (-((c : ℝ) * (2 * r) ^ 2 / 2)) := Real.exp_pos _
  have hΦm : ∀ t ∈ Set.Icc (-(2 * r)) (2 * r),
      Real.exp (-((c : ℝ) * (2 * r) ^ 2 / 2)) ≤ ‖charFun (P'.map Z) t‖ := by
    intro t ht
    rw [hΦnorm, Real.exp_le_exp]
    have ht2 : t ^ 2 ≤ (2 * r) ^ 2 := sq_le_sq' ht.1 ht.2
    have hc0 : (0 : ℝ) ≤ c := c.2
    nlinarith
  have hbound := eventually_sum_one_sub_norm_charFun_sq_le hX hind hunif hm0 hΦm
  have hcont : ∀ n, Continuous (fun t ↦ ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)) :=
    fun n ↦ continuous_finsetSum _ fun j _ ↦ continuous_const.sub (continuous_charFun.norm.pow 2)
  have hnonneg : ∀ n t, 0 ≤ ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2) := fun n t ↦
    Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))
  have hA : ∀ s, 0 < s → s ≤ 2 * r → Tendsto (fun n ↦ ∫ t in -s..s,
      ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)) atTop (𝓝 (∫ t in -s..s, (c : ℝ) * t ^ 2)) := by
    intro s hs hsR
    refine tendsto_intervalIntegral_of_bound
      (C := -Real.log ((Real.exp (-((c : ℝ) * (2 * r) ^ 2 / 2)) / 2) ^ 2)) hcont ?_ hpt
    filter_upwards [hbound] with n hn t ht
    rw [abs_of_nonneg (hnonneg n t)]
    refine hn t ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint : ∀ s : ℝ, ∫ t in -s..s, (c : ℝ) * t ^ 2 = 2 * c * s ^ 3 / 3 := by
    intro s
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hkernel : ∀ n, ∑ j, ∫ x, (3 - 4 * Real.sinc (r * x) + Real.sinc (2 * r * x))
      ∂(symmLaw (P.map (X n j))) =
      2 / r * (∫ t in -r..r, ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)) -
        1 / (4 * r) * (∫ t in -(2 * r)..(2 * r), ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2)) := by
    intro n
    have e1 : ∫ t in -r..r, ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2) =
        ∑ j, ∫ t in -r..r, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2) :=
      intervalIntegral.integral_finsetSum fun j _ ↦
        (continuous_const.sub (continuous_charFun.norm.pow 2)).intervalIntegrable _ _
    have e2 : ∫ t in -(2 * r)..(2 * r), ∑ j, (1 - ‖charFun (P.map (X n j)) t‖ ^ 2) =
        ∑ j, ∫ t in -(2 * r)..(2 * r), (1 - ‖charFun (P.map (X n j)) t‖ ^ 2) :=
      intervalIntegral.integral_finsetSum fun j _ ↦
        (continuous_const.sub (continuous_charFun.norm.pow 2)).intervalIntegrable _ _
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ integral_sinc_kernel _ hr0
  have hQ : Tendsto (fun n ↦ ∑ j, ∫ x, (3 - 4 * Real.sinc (r * x) + Real.sinc (2 * r * x))
      ∂(symmLaw (P.map (X n j)))) atTop (𝓝 0) := by
    simp_rw [hkernel]
    have h1 := (hA r hr0 (by linarith)).const_mul (2 / r)
    have h2 := (hA (2 * r) hR0 le_rfl).const_mul (1 / (4 * r))
    have := h1.sub h2
    rw [hint, hint] at this
    convert this using 2
    field_simp
    ring
  have hQ2 : Tendsto (fun n ↦ (∑ j, ∫ x, (3 - 4 * Real.sinc (r * x) + Real.sinc (2 * r * x))
      ∂(symmLaw (P.map (X n j)))) / 2) atTop (𝓝 0) := by
    have := hQ.div_const 2
    rwa [zero_div] at this
  refine squeeze_zero (fun n ↦ Finset.sum_nonneg fun j _ ↦ measureReal_nonneg) (fun n ↦ ?_) hQ2
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hS : MeasurableSet {x : ℝ | ε ≤ |x|} := measurableSet_le measurable_const
    continuous_abs.measurable
  have hK : Integrable (fun x ↦ 3 - 4 * Real.sinc (r * x) + Real.sinc (2 * r * x))
      (symmLaw (P.map (X n j))) :=
    ((integrable_const _).sub ((integrable_sinc_mul_real _ r).const_mul 4)).add
      (integrable_sinc_mul_real _ (2 * r))
  have hle : ∀ x, {x : ℝ | ε ≤ |x|}.indicator (fun _ ↦ (2 : ℝ)) x ≤
      3 - 4 * Real.sinc (r * x) + Real.sinc (2 * r * x) := by
    intro x
    by_cases hx : ε ≤ |x|
    · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | ε ≤ |x|} from hx)]
      have h10 : 10 ≤ |r * x| := by
        rw [abs_mul, abs_of_pos hr0]
        calc (10 : ℝ) = 10 / ε * ε := by field_simp
          _ ≤ 10 / ε * |x| := by gcongr
      have := two_le_sinc_comb h10
      rwa [← mul_assoc] at this
    · rw [Set.indicator_of_notMem (show x ∉ {x : ℝ | ε ≤ |x|} from hx)]
      have := sinc_comb_nonneg (r * x)
      rwa [← mul_assoc] at this
  have := integral_mono ((integrable_const (2 : ℝ)).indicator hS) hK hle
  rw [integral_indicator_const _ hS, smul_eq_mul] at this
  linarith

/-- Desymmetrization: `μ{|x| > 2ε} ≤ 2 μ̃{|x| ≥ ε}` when `μ{|x| > ε} ≤ 1/2`. -/
lemma measureReal_lt_abs_le_two_mul_symmLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] {ε : ℝ}
    (hμ : μ.real {x | ε < |x|} ≤ 1 / 2) :
    μ.real {x | 2 * ε < |x|} ≤ 2 * (symmLaw μ).real {x | ε ≤ |x|} := by
  have hA : MeasurableSet {x : ℝ | 2 * ε < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hB : MeasurableSet {x : ℝ | ε < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hsub : {x : ℝ | 2 * ε < |x|} ×ˢ {x : ℝ | ε < |x|}ᶜ ⊆
      (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {x | ε ≤ |x|} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, Set.mem_preimage] at hx hy ⊢
    have := abs_sub_abs_le_abs_sub x y
    linarith
  have hprod : (μ.prod μ).real ({x : ℝ | 2 * ε < |x|} ×ˢ {x : ℝ | ε < |x|}ᶜ) =
      μ.real {x | 2 * ε < |x|} * μ.real {x : ℝ | ε < |x|}ᶜ := by
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hmap : (symmLaw μ).real {x | ε ≤ |x|} =
      (μ.prod μ).real ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {x | ε ≤ |x|}) := by
    rw [symmLaw, map_measureReal_apply (by fun_prop)
      (measurableSet_le measurable_const continuous_abs.measurable)]
  have hBc : 1 / 2 ≤ μ.real {x : ℝ | ε < |x|}ᶜ := by
    rw [probReal_compl_eq_one_sub hB]
    linarith
  have hA0 : 0 ≤ μ.real {x | 2 * ε < |x|} := measureReal_nonneg
  calc μ.real {x | 2 * ε < |x|}
      ≤ 2 * (μ.real {x | 2 * ε < |x|} * μ.real {x : ℝ | ε < |x|}ᶜ) := by nlinarith
    _ = 2 * (μ.prod μ).real ({x : ℝ | 2 * ε < |x|} ×ˢ {x : ℝ | ε < |x|}ᶜ) := by rw [hprod]
    _ ≤ 2 * (μ.prod μ).real ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' {x | ε ≤ |x|}) :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by norm_num)
    _ = 2 * (symmLaw μ).real {x | ε ≤ |x|} := by rw [hmap]

/-- Necessity of condition (i) of Theorem 6.16. -/
theorem tendsto_sum_measureReal_of_tendstoInDistribution {X : (n : ℕ) → ι n → Ω → ℝ}
    (hX : ∀ n j, Measurable (X n j)) (hind : ∀ n, iIndepFun (X n) P)
    (hsmall : ∀ δ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ j, P.real {ω | δ < |X n j ω|} ≤ η)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {b : ℝ} {c : ℝ≥0} (hZlaw : HasLaw Z (gaussianReal b c) P')
    (hconv : TendstoInDistribution (fun n ω ↦ ∑ j, X n j ω) atTop Z (fun _ ↦ P) P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |X n j ω|}) atTop (𝓝 0) := by
  have hT := (tendsto_sum_symmLaw_tail hX hind hsmall hZlaw hconv).2 (ε / 2) (half_pos hε)
  have hT2 : Tendsto (fun n ↦ 2 * ∑ j, (symmLaw (P.map (X n j))).real {x | ε / 2 ≤ |x|})
      atTop (𝓝 0) := by
    have := hT.const_mul 2
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun j _ ↦
    measureReal_nonneg) ?_ hT2
  filter_upwards [hsmall (ε / 2) (half_pos hε) (1 / 2) (by norm_num)] with n hn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hm : ∀ a : ℝ, MeasurableSet {x : ℝ | a < |x|} := fun a ↦
    measurableSet_lt measurable_const continuous_abs.measurable
  have h := measureReal_lt_abs_le_two_mul_symmLaw (P.map (X n j)) (ε := ε / 2) (by
    rw [map_measureReal_apply (hX n j) (hm _)]
    exact hn j)
  rw [map_measureReal_apply (hX n j) (hm _), show 2 * (ε / 2) = ε by ring] at h
  exact h

omit [IsProbabilityMeasure P] [∀ n, Fintype (ι n)] in
/-- Uniform smallness in probability from nullness. -/
lemma hsmall_of_null {X : (n : ℕ) → ι n → Ω → ℝ} (hX : ∀ n j, Measurable (X n j))
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ j, P.real {ω | δ < |X n j ω|} ≤ η := by
  intro δ hδ η hη
  set a := min δ 1 with ha
  have ha0 : 0 < a := lt_min hδ one_pos
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (a * η) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hnull.eventually_lt_const hpos] with n hn j
  have hj : ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P ≤ ENNReal.ofReal (a * η) :=
    ((le_iSup (fun j ↦ ∫⁻ ω, min ‖X n j ω‖ₑ 1 ∂P) j).trans hn.le)
  have hsub : {ω | δ < |X n j ω|} ⊆ {ω | ENNReal.ofReal a ≤ min ‖X n j ω‖ₑ 1} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine le_min ?_ ?_
    · rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by linarith [min_le_left δ 1])
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (min_le_right δ 1)
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P) (f := fun ω ↦ min ‖X n j ω‖ₑ 1)
    (((hX n j).enorm.min (measurable_const : Measurable fun _ : Ω ↦ (1 : ℝ≥0∞))).aemeasurable)
    (ENNReal.ofReal a)
  have h1 : ENNReal.ofReal a * P {ω | δ < |X n j ω|} ≤ ENNReal.ofReal a * ENNReal.ofReal η := by
    calc ENNReal.ofReal a * P {ω | δ < |X n j ω|}
        ≤ ENNReal.ofReal a * P {ω | ENNReal.ofReal a ≤ min ‖X n j ω‖ₑ 1} := by
          gcongr
      _ ≤ ENNReal.ofReal (a * η) := hmk.trans hj
      _ = ENNReal.ofReal a * ENNReal.ofReal η := ENNReal.ofReal_mul ha0.le
  have h2 : P {ω | δ < |X n j ω|} ≤ ENNReal.ofReal η :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top).mp h1
  exact ENNReal.toReal_le_of_le_ofReal hη.le h2

omit [IsProbabilityMeasure P] in
/-- Finite sums of probabilities tend to `0` in `[0, ∞]` iff in `ℝ`. -/
lemma tendsto_sum_measure_iff_real [IsFiniteMeasure P] (s : (n : ℕ) → ι n → Set Ω) :
    Tendsto (fun n ↦ ∑ j, P (s n j)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∑ j, P.real (s n j)) atTop (𝓝 0) := by
  have heq : ∀ n, ∑ j, P (s n j) = ENNReal.ofReal (∑ j, P.real (s n j)) := by
    intro n
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ measureReal_nonneg)]
    exact Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  simp_rw [heq]
  constructor
  · intro h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    refine this.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ measureReal_nonneg)
  · intro h
    have := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at this

end Arrays

/-! ### Truncation at level `1` -/

/-- Truncation at level `1`: `x 1{|x| ≤ 1}`. -/
noncomputable def trunc1 (x : ℝ) : ℝ := if |x| ≤ 1 then x else 0

lemma measurable_trunc1 : Measurable trunc1 :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id
    measurable_const

lemma abs_trunc1_le_one (x : ℝ) : |trunc1 x| ≤ 1 := by
  unfold trunc1
  split_ifs with h
  · exact h
  · simp

lemma abs_trunc1_le (x : ℝ) : |trunc1 x| ≤ |x| := by
  unfold trunc1
  split_ifs with h
  · exact le_rfl
  · simp

lemma trunc1_of_abs_le {x : ℝ} (h : |x| ≤ 1) : trunc1 x = x := by
  simp [trunc1, h]

lemma indicator_abs_le_one_eq_trunc1 {Ω : Type*} (X : Ω → ℝ) (ω : Ω) :
    {ω | |X ω| ≤ 1}.indicator X ω = trunc1 (X ω) := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, trunc1]

/-- A uniform bound on a sequence of nonnegative reals squeezed between `t² (1 - 5t²/12) V` and
`t² V` for all small `t`, whose limits are `c t²`, forces `V → c`. -/
lemma tendsto_of_sandwich_sq {V : ℕ → ℝ} {G : ℕ → ℝ → ℝ} {c : ℝ}
    (hG : ∀ t, Tendsto (fun n ↦ G n t) atTop (𝓝 (c * t ^ 2)))
    (hlow : ∀ n t, 0 < t → t ≤ 1 / 2 → t ^ 2 * (1 - 5 * t ^ 2 / 12) * V n ≤ G n t)
    (hup : ∀ n t, 0 < t → t ≤ 1 / 2 → G n t ≤ t ^ 2 * V n) :
    Tendsto V atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hK : 0 < |c| + 1 := by positivity
  set t := min (1 / 2) (δ / (4 * (|c| + 1))) with htdef
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ δ / (4 * (|c| + 1)) := min_le_right _ _
  have htt : 0 < t ^ 2 := by positivity
  have hqt : 5 * t ^ 2 / 12 ≤ t := by nlinarith
  have hq0 : 0 ≤ 5 * t ^ 2 / 12 := by positivity
  have hW : Tendsto (fun n ↦ G n t / t ^ 2) atTop (𝓝 c) := by
    have := (hG t).div_const (t ^ 2)
    rwa [mul_div_assoc, div_self htt.ne', mul_one] at this
  rw [Metric.tendsto_nhds] at hW
  filter_upwards [hW (δ / 2) (half_pos hδ), hW 1 one_pos] with n hn1 hn2
  rw [Real.dist_eq] at hn1 hn2 ⊢
  have hup' : G n t / t ^ 2 ≤ V n := by
    rw [div_le_iff₀ htt]; linarith [hup n t ht0 ht1]
  have hlow' : (1 - 5 * t ^ 2 / 12) * V n ≤ G n t / t ^ 2 := by
    rw [le_div_iff₀ htt]; nlinarith [hlow n t ht0 ht1]
  have hWb : G n t / t ^ 2 ≤ |c| + 1 := by
    have := (abs_lt.mp hn2).2; linarith [le_abs_self c]
  have hV : V n ≤ 2 * (|c| + 1) := by
    by_cases hV0 : V n ≤ 0
    · linarith
    · nlinarith
  have hdiff : V n - G n t / t ^ 2 ≤ δ / 2 := by
    have h1 : V n - G n t / t ^ 2 ≤ 5 * t ^ 2 / 12 * V n := by linarith
    have h2 : 5 * t ^ 2 / 12 * V n ≤ t * (2 * (|c| + 1)) := by
      by_cases hV0 : V n ≤ 0
      · nlinarith
      · nlinarith
    have h3 : t * (2 * (|c| + 1)) ≤ δ / 2 := by
      calc t * (2 * (|c| + 1)) ≤ δ / (4 * (|c| + 1)) * (2 * (|c| + 1)) := by gcongr
        _ = δ / 2 := by field_simp; ring
    linarith
  have := abs_lt.mp hn1
  rw [abs_lt]
  constructor <;> linarith

/-- Convergence of `F_n = G_n exp (i t B_n)` and of `G_n` to Gaussian characteristic functions
forces `B_n → b`. -/
lemma tendsto_of_charFun_eq_mul_cexp {B : ℕ → ℝ} {b c : ℝ} {F G : ℕ → ℝ → ℂ}
    (hF : ∀ t : ℝ, Tendsto (fun n ↦ F n t) atTop
      (𝓝 (Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ) * Complex.exp (t * b * Complex.I))))
    (hG : ∀ t : ℝ, Tendsto (fun n ↦ G n t) atTop (𝓝 (Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ))))
    (hrel : ∀ n (t : ℝ), F n t = G n t * Complex.exp (t * B n * Complex.I)) :
    Tendsto B atTop (𝓝 b) := by
  refine tendsto_of_tendsto_cexp fun t ↦ ?_
  have hne : Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hdiv := (hF t).div (hG t) hne
  rw [mul_div_cancel_left₀ _ hne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(hG t).eventually_ne hne] with n hn
  show F n t / G n t = Complex.exp (t * B n * Complex.I)
  rw [hrel n t, mul_div_cancel_left₀ _ hn]

/-- If `F_n = G_n e_n` with `F_n → a` and `G_n → b ≠ 0`, then `e_n → a / b`. -/
lemma tendsto_of_eq_mul {F G e : ℕ → ℂ} {a b : ℂ} (hF : Tendsto F atTop (𝓝 a))
    (hG : Tendsto G atTop (𝓝 b)) (hb : b ≠ 0) (hrel : ∀ n, F n = G n * e n) :
    Tendsto e atTop (𝓝 (a / b)) := by
  have hdiv := hF.div hG hb
  refine hdiv.congr' ?_
  filter_upwards [hG.eventually_ne hb] with n hn
  show F n / G n = e n
  rw [hrel n, mul_div_cancel_left₀ _ hn]

/-- If `exp (i t B_n)` converges for every `t` to a function continuous at `0`, then `B_n` has a
convergent subsequence (the Dirac laws `δ_{B_n}` are tight). -/
lemma exists_subseq_tendsto_of_tendsto_cexp {B : ℕ → ℝ} {f : ℝ → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t : ℝ, Tendsto (fun n ↦ Complex.exp (t * B n * Complex.I)) atTop (𝓝 (f t))) :
    ∃ (b₀ : ℝ) (ρ : ℕ → ℕ), StrictMono ρ ∧ Tendsto (B ∘ ρ) atTop (𝓝 b₀) := by
  have e : ∀ x t : ℝ, charFun (Measure.dirac x) t = Complex.exp (t * x * Complex.I) := by
    intro x t
    rw [charFun_dirac, RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf
  have ht : IsTightMeasureSet (Set.range fun n ↦ Measure.dirac (B n)) :=
    isTightMeasureSet_of_tendsto_charFun hf fun t ↦ by simp only [e]; exact h t
  obtain ⟨K, hK, hKμ⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht) (1 / 2) (by norm_num)
  have hmem : ∀ n, B n ∈ K := by
    intro n
    by_contra hn
    have := hKμ _ ⟨n, rfl⟩
    rw [Measure.dirac_apply_of_mem (Set.mem_compl hn)] at this
    exact absurd this (not_le.mpr (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top))
  obtain ⟨b₀, _, ρ, hρ, hB⟩ := hK.tendsto_subseq hmem
  exact ⟨b₀, ρ, hρ, hB⟩

section Trunc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {ξ η : (n : ℕ) → ι n → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Two sequences of random variables that agree off sets of vanishing measure differ by a
sequence tending to `0` in measure. -/
lemma tendstoInMeasure_sub_of_eq_off {Y X : ℕ → Ω → ℝ} {S : ℕ → Set Ω}
    (hS : Tendsto (fun n ↦ P (S n)) atTop (𝓝 0)) (heq : ∀ n ω, ω ∉ S n → Y n ω = X n ω) :
    TendstoInMeasure P (Y - X) atTop 0 := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun n ↦ zero_le)
    (fun n ↦ measure_mono ?_)
  intro ω hω
  by_contra h
  change ε ≤ edist (Y n ω - X n ω) 0 at hω
  rw [heq n ω h, sub_self, edist_self] at hω
  exact absurd hω (not_le.mpr hε)

omit [IsProbabilityMeasure P] in
/-- Row sums and truncated row sums differ by a sequence tending to `0` in measure when
`∑_j P{|ξ_nj| > 1} → 0`. -/
lemma tendstoInMeasure_rowSum_sub_trunc (hη : ∀ n j ω, η n j ω = trunc1 (ξ n j ω))
    (hi1 : Tendsto (fun n ↦ ∑ j, P {ω | 1 < |ξ n j ω|}) atTop (𝓝 0)) :
    TendstoInMeasure P ((fun n ω ↦ ∑ j, ξ n j ω) - fun n ω ↦ ∑ j, η n j ω) atTop 0 ∧
      TendstoInMeasure P ((fun n ω ↦ ∑ j, η n j ω) - fun n ω ↦ ∑ j, ξ n j ω) atTop 0 := by
  have hS : Tendsto (fun n ↦ P (⋃ j, {ω | 1 < |ξ n j ω|})) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi1 (fun n ↦ zero_le)
      (fun n ↦ measure_iUnion_fintype_le P _)
  have heq : ∀ n ω, ω ∉ ⋃ j, {ω | 1 < |ξ n j ω|} → ∑ j, ξ n j ω = ∑ j, η n j ω := by
    intro n ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hω
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hη, trunc1_of_abs_le (hω j)]
  exact ⟨tendstoInMeasure_sub_of_eq_off hS heq,
    tendstoInMeasure_sub_of_eq_off hS fun n ω h ↦ (heq n ω h).symm⟩

/-- Under condition (i), the centered truncated array satisfies the Lindeberg condition. -/
lemma lindeberg_trunc (hξ : ∀ n j, Measurable (ξ n j)) (hη : ∀ n j ω, η n j ω = trunc1 (ξ n j ω))
    (hi : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | ε < |η n j ω - ∫ ω', η n j ω' ∂P|}.indicator
      (fun ω ↦ (η n j ω - ∫ ω', η n j ω' ∂P) ^ 2) ω ∂P) atTop (𝓝 0) := by
  intro ε hε
  have hηm : ∀ n j, Measurable (η n j) := by
    intro n j
    have : η n j = trunc1 ∘ ξ n j := funext (hη n j)
    rw [this]
    exact measurable_trunc1.comp (hξ n j)
  have hηb : ∀ n j ω, |η n j ω| ≤ 1 := fun n j ω ↦ by rw [hη]; exact abs_trunc1_le_one _
  have hηint : ∀ n j, Integrable (η n j) P := fun n j ↦
    Integrable.of_bound (hηm n j).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hηb n j ω)
  have hb1 : ∀ n j, |∫ ω, η n j ω ∂P| ≤ 1 := by
    intro n j
    have := norm_integral_le_of_norm_le_const (μ := P) (f := η n j) (C := 1)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hηb n j ω)
    simpa using this
  have hm : ∀ n j (a : ℝ), MeasurableSet {ω | a < |ξ n j ω|} := fun n j a ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hξ n j))
  have hb : ∀ᶠ n in atTop, ∀ j, |∫ ω, η n j ω ∂P| ≤ ε / 2 := by
    have h4 := hi (ε / 4) (by positivity)
    filter_upwards [h4.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)] with n hn j
    have hsingle : P.real {ω | ε / 4 < |ξ n j ω|} ≤ ε / 4 :=
      (Finset.single_le_sum (f := fun j ↦ P.real {ω | ε / 4 < |ξ n j ω|})
        (fun j _ ↦ measureReal_nonneg) (Finset.mem_univ j)).trans hn.le
    have hpt : ∀ ω, |η n j ω| ≤ ε / 4 + {ω | ε / 4 < |ξ n j ω|}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      by_cases h : ε / 4 < |ξ n j ω|
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ε / 4 < |ξ n j ω|} from h)]
        linarith [hηb n j ω]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε / 4 < |ξ n j ω|} from h)]
        have := abs_trunc1_le (ξ n j ω)
        rw [← hη] at this
        linarith [not_lt.mp h]
    have hi1 : Integrable (fun ω ↦ {ω | ε / 4 < |ξ n j ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (integrable_const _).indicator (hm n j _)
    calc |∫ ω, η n j ω ∂P| ≤ ∫ ω, |η n j ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (ε / 4 + {ω | ε / 4 < |ξ n j ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
          integral_mono (hηint n j).abs ((integrable_const _).add hi1) hpt
      _ = ε / 4 + P.real {ω | ε / 4 < |ξ n j ω|} := by
          rw [integral_add (integrable_const _) hi1, integral_const,
            integral_indicator_const _ (hm n j _)]
          simp
      _ ≤ ε / 2 := by linarith
  have h4 : Tendsto (fun n ↦ 4 * ∑ j, P.real {ω | ε / 2 < |ξ n j ω|}) atTop (𝓝 0) := by
    have := (hi (ε / 2) (half_pos hε)).const_mul 4
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun j _ ↦
    lindebergTail_nonneg _ _) ?_ h4
  filter_upwards [hb] with n hbn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set b := ∫ ω', η n j ω' ∂P with hbdef
  have hζm : Measurable (fun ω ↦ η n j ω - b) := (hηm n j).sub_const _
  have hζb : ∀ ω, |η n j ω - b| ≤ 2 := fun ω ↦ by
    have := abs_sub (η n j ω) b
    linarith [hηb n j ω, hb1 n j]
  have hS : MeasurableSet {ω | ε < |η n j ω - b|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hζm)
  have hsq : Integrable (fun ω ↦ (η n j ω - b) ^ 2) P :=
    Integrable.of_bound (hζm.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      nlinarith [hζb ω, abs_nonneg (η n j ω - b)])
  have hpt2 : ∀ ω, {ω | ε < |η n j ω - b|}.indicator (fun ω ↦ (η n j ω - b) ^ 2) ω ≤
      {ω | ε / 2 < |ξ n j ω|}.indicator (fun _ ↦ (4 : ℝ)) ω := by
    intro ω
    by_cases h : ε < |η n j ω - b|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ε < |η n j ω - b|} from h)]
      have hb' := hbn j
      have h1 : ε / 2 < |η n j ω| := by
        have := abs_sub (η n j ω) b
        linarith
      have h2 : ε / 2 < |ξ n j ω| := by
        have := abs_trunc1_le (ξ n j ω)
        rw [← hη] at this
        linarith
      rw [Set.indicator_of_mem (show ω ∈ {ω | ε / 2 < |ξ n j ω|} from h2)]
      nlinarith [hζb ω, abs_nonneg (η n j ω - b), sq_abs (η n j ω - b)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε < |η n j ω - b|} from h)]
      exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
  calc ∫ ω, {ω | ε < |η n j ω - b|}.indicator (fun ω ↦ (η n j ω - b) ^ 2) ω ∂P
      ≤ ∫ ω, {ω | ε / 2 < |ξ n j ω|}.indicator (fun _ ↦ (4 : ℝ)) ω ∂P :=
        integral_mono (hsq.indicator hS) ((integrable_const _).indicator (hm n j _)) hpt2
    _ = 4 * P.real {ω | ε / 2 < |ξ n j ω|} := by
        rw [integral_indicator_const _ (hm n j _), smul_eq_mul, mul_comm]

omit [IsProbabilityMeasure P] in
/-- The characteristic function of a row sum is that of the centered row sum times
`exp (i t ∑_j E η_nj)`. -/
lemma charFun_rowSum_eq_mul (hηm : ∀ n j, Measurable (η n j)) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ j, η n j ω)) t =
      charFun (P.map (fun ω ↦ ∑ j, (η n j ω - ∫ ω', η n j ω' ∂P))) t *
        Complex.exp (t * (∑ j, ∫ ω', η n j ω' ∂P) * Complex.I) := by
  have hmeas : Measurable (fun ω ↦ ∑ j, (η n j ω - ∫ ω', η n j ω' ∂P)) :=
    Finset.measurable_sum _ fun j _ ↦ (hηm n j).sub_const _
  have heq : (fun ω ↦ ∑ j, η n j ω) = (fun x ↦ x + ∑ j, ∫ ω', η n j ω' ∂P) ∘
      (fun ω ↦ ∑ j, (η n j ω - ∫ ω', η n j ω' ∂P)) := by
    funext ω
    simp [Finset.sum_sub_distrib]
  rw [heq, ← Measure.map_map (measurable_add_const _) hmeas, charFun_map_add_const,
    RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

end Trunc

/-! ### Theorem 6.16, finite rows -/

section GaussianFinite

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → ℝ}

omit [IsProbabilityMeasure P'] in
lemma variance_eq_moments_map {Y : Ω → ℝ} (hY : Measurable Y) (hb : ∀ ω, |Y ω| ≤ 1) :
    Var[Y; P] = ∫ x, x ^ 2 ∂(P.map Y) - (∫ x, x ∂(P.map Y)) ^ 2 := by
  have h2 : MemLp Y 2 P := MemLp.of_bound hY.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)
  rw [variance_eq_sub h2, integral_map hY.aemeasurable (by fun_prop),
    integral_map hY.aemeasurable (by fun_prop)]
  rfl

/-- [kallenberg2021], Theorem 6.16, main equivalence (finite rows), in the form of
`Kallenberg.tendstoInDistribution_gaussian_iff`, with the fields of the null array. -/
theorem tendstoInDistribution_gaussian_iff_aux
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    {b : ℝ} {c : ℝ≥0} {Z : Ω' → ℝ} (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal b c) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop Z (fun _ ↦ P) P' ↔
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ∑ j, ∫ ω, {ω | |ξ n j ω| ≤ 1}.indicator (ξ n j) ω ∂P) atTop (𝓝 b) ∧
        Tendsto (fun n ↦ ∑ j, Var[{ω | |ξ n j ω| ≤ 1}.indicator (ξ n j); P]) atTop
          (𝓝 (c : ℝ)) := by
  obtain ⟨η, hηdef⟩ : ∃ η : (n : ℕ) → Fin (m n) → Ω → ℝ,
      η = fun n j ↦ {ω | |ξ n j ω| ≤ 1}.indicator (ξ n j) := ⟨_, rfl⟩
  have hgoal : ∀ n j, {ω | |ξ n j ω| ≤ 1}.indicator (ξ n j) = η n j := by
    intro n j; rw [hηdef]
  simp_rw [hgoal]
  have hη : ∀ n j ω, η n j ω = trunc1 (ξ n j ω) := by
    intro n j ω
    rw [← hgoal, indicator_abs_le_one_eq_trunc1]
  have hηm : ∀ n j, Measurable (η n j) := by
    intro n j
    have : η n j = trunc1 ∘ ξ n j := funext (hη n j)
    rw [this]
    exact measurable_trunc1.comp (hξ n j)
  have hηb : ∀ n j ω, |η n j ω| ≤ 1 := fun n j ω ↦ by rw [hη]; exact abs_trunc1_le_one _
  have hηind : ∀ n, iIndepFun (η n) P := by
    intro n
    have := (hind n).comp (fun _ ↦ trunc1) (fun _ ↦ measurable_trunc1)
    convert this using 1
    funext j ω
    exact hη n j ω
  have hζind : ∀ n, iIndepFun (fun j ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) P := fun n ↦
    (hηind n).comp (fun j x ↦ x - ∫ ω', η n j ω' ∂P) (fun j ↦ measurable_id.sub_const _)
  have hζm : ∀ n j, Measurable (fun ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) := fun n j ↦
    (hηm n j).sub_const _
  have hζ2 : ∀ᶠ n in atTop, ∀ j, MemLp (fun ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) 2 P := by
    refine Eventually.of_forall fun n j ↦ ?_
    have hint : MemLp (η n j) 2 P := MemLp.of_bound (hηm n j).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hηb n j ω)
    exact hint.sub (memLp_const _)
  have hζ0 : ∀ᶠ n in atTop, ∀ j, ∫ ω, (η n j ω - ∫ ω', η n j ω' ∂P) ∂P = 0 := by
    refine Eventually.of_forall fun n j ↦ ?_
    have hint : Integrable (η n j) P := Integrable.of_bound (hηm n j).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hηb n j ω)
    rw [integral_sub hint (integrable_const _), integral_const]
    simp
  have hVar : ∀ n j, Var[η n j; P] = ∫ ω, (η n j ω - ∫ ω', η n j ω' ∂P) ^ 2 ∂P := fun n j ↦
    variance_eq_integral (hηm n j).aemeasurable
  have hsmallξ := hsmall_of_null hξ hnull
  have hsmallη : ∀ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, P.real {ω | δ < |η n j ω|} ≤ ε := by
    intro δ hδ ε hε
    filter_upwards [hsmallξ δ hδ ε hε] with n hn j
    refine le_trans (measureReal_mono fun ω hω ↦ ?_) (hn j)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have := abs_trunc1_le (ξ n j ω)
    rw [← hη] at this
    linarith
  have hsumη : ∀ n, Measurable (fun ω ↦ ∑ j, η n j ω) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ hηm n j
  have hsumξ : ∀ n, Measurable (fun ω ↦ ∑ j, ξ n j ω) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ hξ n j
  have hcharGauss : ∀ t : ℝ, charFun (P'.map Z) t =
      Complex.exp ((-(t ^ 2 / 2) * c : ℝ) : ℂ) * Complex.exp (t * b * Complex.I) := by
    intro t
    rw [hZlaw.map_eq, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  constructor
  · intro hconv
    have hi_real : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0) :=
      fun ε hε ↦ tendsto_sum_measureReal_of_tendstoInDistribution hξ hind hsmallξ hZlaw hconv hε
    have hi : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0) :=
      fun ε hε ↦ (tendsto_sum_measure_iff_real (fun n j ↦ {ω | ε < |ξ n j ω|})).mpr (hi_real ε hε)
    have hdiff := tendstoInMeasure_rowSum_sub_trunc (P := P) hη (hi 1 one_pos)
    have hconvη : TendstoInDistribution (fun n ω ↦ ∑ j, η n j ω) atTop Z (fun _ ↦ P) P' :=
      tendstoInDistribution_of_tendstoInMeasure_sub (fun n ω ↦ ∑ j, η n j ω) Z hconv hdiff.2
        fun n ↦ (hsumη n).aemeasurable
    have hgη := (tendsto_sum_symmLaw_tail hηm hηind hsmallη hZlaw hconvη).1
    have hbd : ∀ n j (t : ℝ), |t| ≤ 1 / 2 →
        t ^ 2 * (1 - 5 * t ^ 2 / 12) * Var[η n j; P] ≤ 1 - ‖charFun (P.map (η n j)) t‖ ^ 2 ∧
          1 - ‖charFun (P.map (η n j)) t‖ ^ 2 ≤ t ^ 2 * Var[η n j; P] := by
      intro n j t ht
      rw [variance_eq_moments_map (hηm n j) (hηb n j)]
      exact one_sub_norm_charFun_sq_bounds _ ((ae_map_iff (hηm n j).aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).mpr
          (ae_of_all _ (hηb n j))) ht
    have hiii : Tendsto (fun n ↦ ∑ j, Var[η n j; P]) atTop (𝓝 (c : ℝ)) := by
      refine tendsto_of_sandwich_sq hgη (fun n t ht0 ht1 ↦ ?_) (fun n t ht0 ht1 ↦ ?_)
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦
          (hbd n j t (by rw [abs_of_pos ht0]; exact ht1)).1
      · rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦
          (hbd n j t (by rw [abs_of_pos ht0]; exact ht1)).2
    have hvarζ : Tendsto (fun n ↦ ∑ j, ∫ ω, (η n j ω - ∫ ω', η n j ω' ∂P) ^ 2 ∂P) atTop
        (𝓝 (c : ℝ)) := by
      simpa only [hVar] using hiii
    have hlin := lindeberg_trunc hξ hη hi_real
    have hG := tendsto_charFun_rowSum_of_lindeberg
      (ξ := fun n j ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) hζm hζind hζ2 hζ0 hvarζ hlin
    have hii : Tendsto (fun n ↦ ∑ j, ∫ ω, η n j ω ∂P) atTop (𝓝 b) := by
      refine tendsto_of_charFun_eq_mul_cexp (c := (c : ℝ))
        (F := fun n t ↦ charFun (P.map (fun ω ↦ ∑ j, η n j ω)) t)
        (G := fun n t ↦ charFun (P.map (fun ω ↦ ∑ j, (η n j ω - ∫ ω', η n j ω' ∂P))) t)
        (fun t ↦ ?_) hG (fun n t ↦ charFun_rowSum_eq_mul hηm n t)
      rw [← hcharGauss t]
      exact hconvη.tendsto_charFun t
    exact ⟨hi, hii, hiii⟩
  · rintro ⟨hi, hii, hiii⟩
    have hi_real : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0) :=
      fun ε hε ↦ (tendsto_sum_measure_iff_real (fun n j ↦ {ω | ε < |ξ n j ω|})).mp (hi ε hε)
    have hdiff := tendstoInMeasure_rowSum_sub_trunc (P := P) hη (hi 1 one_pos)
    have hvarζ : Tendsto (fun n ↦ ∑ j, ∫ ω, (η n j ω - ∫ ω', η n j ω' ∂P) ^ 2 ∂P) atTop
        (𝓝 (c : ℝ)) := by
      simpa only [hVar] using hiii
    have hlin := lindeberg_trunc hξ hη hi_real
    have hG := tendsto_charFun_rowSum_of_lindeberg
      (ξ := fun n j ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) hζm hζind hζ2 hζ0 hvarζ hlin
    have hconvη : TendstoInDistribution (fun n ω ↦ ∑ j, η n j ω) atTop Z (fun _ ↦ P) P' := by
      refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ (hsumη n).aemeasurable)
        hZ.aemeasurable fun t ↦ ?_
      rw [hcharGauss t]
      simp_rw [charFun_rowSum_eq_mul hηm _ t]
      have hB : Tendsto (fun n ↦ Complex.exp (t * (∑ j, ∫ ω', η n j ω' ∂P) * Complex.I)) atTop
          (𝓝 (Complex.exp (t * b * Complex.I))) := by
        have h1 := ((Complex.continuous_ofReal.tendsto b).comp hii).const_mul (t : ℂ)
        have h2 := h1.mul_const Complex.I
        exact (Complex.continuous_exp.tendsto _).comp h2
      exact (hG t).mul hB
    exact tendstoInDistribution_of_tendstoInMeasure_sub (fun n ω ↦ ∑ j, ξ n j ω) Z hconvη
      hdiff.1 fun n ↦ (hsumξ n).aemeasurable

omit [IsProbabilityMeasure P'] in
/-- Under condition (i), every distributional limit of the row sums of an array with independent
finite rows is Gaussian. -/
theorem exists_eq_gaussianReal_of_tendstoInDistribution
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hi : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0))
    {ν : ProbabilityMeasure ℝ}
    (hconv : TendstoInDistribution (fun n ω ↦ ∑ j, ξ n j ω) atTop id (fun _ ↦ P)
      (ν : Measure ℝ)) :
    ∃ (b : ℝ) (v : ℝ≥0), (ν : Measure ℝ) = gaussianReal b v := by
  obtain ⟨η, hηdef⟩ : ∃ η : (n : ℕ) → Fin (m n) → Ω → ℝ,
      η = fun n j ↦ {ω | |ξ n j ω| ≤ 1}.indicator (ξ n j) := ⟨_, rfl⟩
  have hη : ∀ n j ω, η n j ω = trunc1 (ξ n j ω) := by
    intro n j ω
    rw [hηdef]
    exact indicator_abs_le_one_eq_trunc1 (ξ n j) ω
  have hηm : ∀ n j, Measurable (η n j) := by
    intro n j
    have : η n j = trunc1 ∘ ξ n j := funext (hη n j)
    rw [this]
    exact measurable_trunc1.comp (hξ n j)
  have hηb : ∀ n j ω, |η n j ω| ≤ 1 := fun n j ω ↦ by rw [hη]; exact abs_trunc1_le_one _
  have hηind : ∀ n, iIndepFun (η n) P := by
    intro n
    have := (hind n).comp (fun _ ↦ trunc1) (fun _ ↦ measurable_trunc1)
    convert this using 1
    funext j ω
    exact hη n j ω
  have hζind : ∀ n, iIndepFun (fun j ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) P := fun n ↦
    (hηind n).comp (fun j x ↦ x - ∫ ω', η n j ω' ∂P) (fun j ↦ measurable_id.sub_const _)
  have hζm : ∀ n j, Measurable (fun ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) := fun n j ↦
    (hηm n j).sub_const _
  have hζ2 : ∀ n j, MemLp (fun ω ↦ η n j ω - ∫ ω', η n j ω' ∂P) 2 P := by
    intro n j
    have hint : MemLp (η n j) 2 P := MemLp.of_bound (hηm n j).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hηb n j ω)
    exact hint.sub (memLp_const _)
  have hζ0 : ∀ n j, ∫ ω, (η n j ω - ∫ ω', η n j ω' ∂P) ∂P = 0 := by
    intro n j
    have hint : Integrable (η n j) P := Integrable.of_bound (hηm n j).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hηb n j ω)
    rw [integral_sub hint (integrable_const _), integral_const]
    simp
  have hVar : ∀ n j, Var[η n j; P] = ∫ ω, (η n j ω - ∫ ω', η n j ω' ∂P) ^ 2 ∂P := fun n j ↦
    variance_eq_integral (hηm n j).aemeasurable
  have hsumη : ∀ n, Measurable (fun ω ↦ ∑ j, η n j ω) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ hηm n j
  have hi_real : ∀ ε > 0, Tendsto (fun n ↦ ∑ j, P.real {ω | ε < |ξ n j ω|}) atTop (𝓝 0) :=
    fun ε hε ↦ (tendsto_sum_measure_iff_real (fun n j ↦ {ω | ε < |ξ n j ω|})).mp (hi ε hε)
  have hdiff := tendstoInMeasure_rowSum_sub_trunc (P := P) hη (hi 1 one_pos)
  have hconvη : TendstoInDistribution (fun n ω ↦ ∑ j, η n j ω) atTop id (fun _ ↦ P)
      (ν : Measure ℝ) :=
    tendstoInDistribution_of_tendstoInMeasure_sub (fun n ω ↦ ∑ j, η n j ω) id hconv hdiff.2
      fun n ↦ (hsumη n).aemeasurable
  have hbd : ∀ n j (t : ℝ), |t| ≤ 1 / 2 →
      t ^ 2 * (1 - 5 * t ^ 2 / 12) * Var[η n j; P] ≤ 1 - ‖charFun (P.map (η n j)) t‖ ^ 2 ∧
        1 - ‖charFun (P.map (η n j)) t‖ ^ 2 ≤ t ^ 2 * Var[η n j; P] := by
    intro n j t ht
    rw [variance_eq_moments_map (hηm n j) (hηb n j)]
    exact one_sub_norm_charFun_sq_bounds _ ((ae_map_iff (hηm n j).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)).mpr
        (ae_of_all _ (hηb n j))) ht
  -- a point `t₀` where the limit characteristic function is not small
  obtain ⟨t₀, ht₀0, ht₀1, ht₀ν⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧
      1 / 2 < ‖charFun (ν : Measure ℝ) t₀‖ := by
    have hc := (continuous_charFun (μ := (ν : Measure ℝ))).continuousAt (x := (0 : ℝ))
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc (1 / 2) (by norm_num)
    have hpos : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (half_pos hδ)
    refine ⟨min (1 / 2) (δ / 2), hpos, min_le_left _ _, ?_⟩
    have h1 := hδ' (x := min (1 / 2) (δ / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    rw [charFun_zero, probReal_univ, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (1 : ℂ) (charFun (ν : Measure ℝ) (min (1 / 2) (δ / 2)))
    rw [norm_sub_rev] at h1
    push_cast at h1
    rw [norm_one] at h2
    linarith
  have hev : ∀ᶠ n in atTop, 1 / 2 < ‖charFun (P.map (fun ω ↦ ∑ j, η n j ω)) t₀‖ := by
    have h := (continuous_norm.tendsto _).comp (hconvη.tendsto_charFun t₀)
    rw [Measure.map_id] at h
    exact h.eventually_const_lt ht₀ν
  have hden : 0 < t₀ ^ 2 * (1 - 5 * t₀ ^ 2 / 12) := by
    have : 5 * t₀ ^ 2 / 12 < 1 := by nlinarith
    have : 0 < 1 - 5 * t₀ ^ 2 / 12 := by linarith
    positivity
  set C := Real.log 4 / (t₀ ^ 2 * (1 - 5 * t₀ ^ 2 / 12)) with hCdef
  have hC0 : 0 ≤ C := div_nonneg (Real.log_nonneg (by norm_num)) hden.le
  have hVb : ∀ᶠ n in atTop, ∑ j, Var[η n j; P] ≤ C := by
    filter_upwards [hev] with n hn
    have h1 := sum_one_sub_norm_charFun_sq_le_of_le hηm hηind (q := 1 / 2) (by norm_num) n t₀
      hn.le
    have h2 : t₀ ^ 2 * (1 - 5 * t₀ ^ 2 / 12) * ∑ j, Var[η n j; P] ≤
        ∑ j, (1 - ‖charFun (P.map (η n j)) t₀‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (hbd n j t₀ (by rw [abs_of_pos ht₀0]; exact ht₀1)).1
    have hlog : -Real.log ((1 / 2 : ℝ) ^ 2) = Real.log 4 := by
      rw [← Real.log_inv]
      norm_num
    rw [hCdef, le_div_iff₀ hden]
    linarith
  have hV0 : ∀ n, 0 ≤ ∑ j, Var[η n j; P] := fun n ↦
    Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _
  obtain ⟨v, hv, ψ, hψ, hψv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).tendsto_subseq
    (x := fun n ↦ min (∑ j, Var[η n j; P]) C) (fun n ↦ ⟨le_min (hV0 n) hC0, min_le_right _ _⟩)
  have hVψ : Tendsto (fun k ↦ ∑ j, ∫ ω, (η (ψ k) j ω - ∫ ω', η (ψ k) j ω' ∂P) ^ 2 ∂P) atTop
      (𝓝 v) := by
    refine hψv.congr' ?_
    filter_upwards [hψ.tendsto_atTop.eventually hVb] with k hk
    simp only [Function.comp_apply, ← hVar]
    exact min_eq_left hk
  have hlin := lindeberg_trunc hξ hη hi_real
  have hGψ := tendsto_charFun_rowSum_of_lindeberg
    (ξ := fun k j ω ↦ η (ψ k) j ω - ∫ ω', η (ψ k) j ω' ∂P) (fun k j ↦ hζm (ψ k) j)
    (fun k ↦ hζind (ψ k)) (Eventually.of_forall fun k j ↦ hζ2 (ψ k) j)
    (Eventually.of_forall fun k j ↦ hζ0 (ψ k) j) hVψ
    (fun ε hε ↦ (hlin ε hε).comp hψ.tendsto_atTop)
  set v' : ℝ≥0 := ⟨v, hv.1⟩ with hv'
  have hvv : ((v' : ℝ≥0) : ℝ) = v := rfl
  have hratio : ∀ t : ℝ, Tendsto (fun k ↦ Complex.exp (t * (∑ j, ∫ ω', η (ψ k) j ω' ∂P) *
      Complex.I)) atTop (𝓝 (charFun (ν : Measure ℝ) t /
        Complex.exp ((-(t ^ 2 / 2) * v : ℝ) : ℂ))) := by
    intro t
    have h1 : Tendsto (fun k ↦ charFun (P.map (fun ω ↦ ∑ j, η (ψ k) j ω)) t) atTop
        (𝓝 (charFun (ν : Measure ℝ) t)) := by
      have := (hconvη.tendsto_charFun t).comp hψ.tendsto_atTop
      rw [Measure.map_id] at this
      exact this
    exact tendsto_of_eq_mul h1 (hGψ t) (Complex.exp_ne_zero _)
      fun k ↦ charFun_rowSum_eq_mul hηm (ψ k) t
  have hexpc : Continuous fun t : ℝ ↦ Complex.exp ((-(t ^ 2 / 2) * v : ℝ) : ℂ) := by fun_prop
  have hfc : ContinuousAt (fun t : ℝ ↦ charFun (ν : Measure ℝ) t /
      Complex.exp ((-(t ^ 2 / 2) * v : ℝ) : ℂ)) 0 :=
    continuous_charFun.continuousAt.div hexpc.continuousAt (Complex.exp_ne_zero _)
  obtain ⟨b₀, ρ, hρ, hb₀⟩ := exists_subseq_tendsto_of_tendsto_cexp hfc hratio
  have hchar : ∀ t : ℝ, charFun (ν : Measure ℝ) t = charFun (gaussianReal b₀ v') t := by
    intro t
    have h1 := (hratio t).comp hρ.tendsto_atTop
    have h2 : Tendsto (fun k ↦ Complex.exp (t * (∑ j, ∫ ω', η (ψ (ρ k)) j ω' ∂P) *
        Complex.I)) atTop (𝓝 (Complex.exp (t * b₀ * Complex.I))) := by
      have h3 := ((Complex.continuous_ofReal.tendsto b₀).comp hb₀).const_mul (t : ℂ)
      have h4 := h3.mul_const Complex.I
      exact (Complex.continuous_exp.tendsto _).comp h4
    have heq := tendsto_nhds_unique h1 h2
    rw [div_eq_iff (Complex.exp_ne_zero _)] at heq
    rw [heq, charFun_gaussianReal, ← Complex.exp_add, hvv]
    congr 1
    push_cast
    ring
  exact ⟨b₀, v', Measure.ext_of_charFun (funext hchar)⟩

/-- [kallenberg2021], Theorem 6.16, tight sums (finite rows), in the form of
`Kallenberg.tendsto_sum_measure_lt_abs_iff_forall_limit_gaussian`, with the fields of the null
array. -/
theorem tendsto_sum_measure_lt_abs_iff_forall_limit_gaussian_aux
    (hξ : ∀ n j, Measurable (ξ n j)) (hind : ∀ n, iIndepFun (ξ n) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) atTop (𝓝 0))
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map (fun ω ↦ ∑ j, ξ n j ω))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j, P {ω | ε < |ξ n j ω|}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun k ω ↦ ∑ j, ξ (φ k) j ω) atTop id (fun _ ↦ P)
          (ν : Measure ℝ) →
        ∃ (b : ℝ) (v : ℝ≥0), (ν : Measure ℝ) = gaussianReal b v := by
  have hsum : ∀ n, Measurable (fun ω ↦ ∑ j, ξ n j ω) := fun n ↦
    Finset.measurable_sum _ fun j _ ↦ hξ n j
  constructor
  · intro hi φ hφ ν hconv
    exact exists_eq_gaussianReal_of_tendstoInDistribution (m := fun k ↦ m (φ k))
      (ξ := fun k ↦ ξ (φ k)) (fun k j ↦ hξ (φ k) j) (fun k ↦ hind (φ k))
      (fun ε hε ↦ (hi ε hε).comp hφ.tendsto_atTop) hconv
  · intro hlim ε hε
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨φ1, hφ1, hφ1'⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
    let μ : ℕ → ProbabilityMeasure ℝ := fun k ↦
      ⟨P.map (fun ω ↦ ∑ j, ξ (ns (φ1 k)) j ω), inferInstance⟩
    have hμt : IsTightMeasureSet (Set.range fun k ↦ (μ k : Measure ℝ)) := by
      refine htight.subset ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨ns (φ1 k), rfl⟩
    have hc : IsCompact (closure (Set.range μ)) :=
      isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using hμt)
    obtain ⟨ν, _, φ2, hφ2, hν⟩ :=
      hc.isSeqCompact (fun k ↦ subset_closure (Set.mem_range_self k))
    have hconv : TendstoInDistribution (fun k ω ↦ ∑ j, ξ ((ns ∘ φ1) (φ2 k)) j ω) atTop id
        (fun _ ↦ P) (ν : Measure ℝ) := by
      refine TendstoInDistribution.of_tendsto_charFun (fun k ↦ (hsum _).aemeasurable)
        measurable_id.aemeasurable fun t ↦ ?_
      rw [Measure.map_id]
      exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t
    obtain ⟨b, v, hbv⟩ := hlim ((ns ∘ φ1) ∘ φ2) (hφ1'.comp hφ2) ν hconv
    have hZlaw : HasLaw (id : ℝ → ℝ) (gaussianReal b v) (ν : Measure ℝ) := by
      rw [hbv]
      exact HasLaw.id
    have hmain := (tendstoInDistribution_gaussian_iff_aux
      (m := fun k ↦ m ((ns ∘ φ1) (φ2 k))) (ξ := fun k ↦ ξ ((ns ∘ φ1) (φ2 k)))
      (fun k j ↦ hξ _ j) (fun k ↦ hind _)
      (hnull.comp (hφ1'.comp hφ2).tendsto_atTop) measurable_id hZlaw).mp hconv
    exact ⟨φ1 ∘ φ2, hmain.1 ε hε⟩

end GaussianFinite

/-! ### Nonnegative rows: Laplace transforms of countable row sums -/

/-- The extended negative exponential is continuous. -/
lemma continuous_expNeg : Continuous ENNReal.expNeg := by
  have h : ENNReal.expNeg = extendedExpNeg := by
    funext x
    unfold ENNReal.expNeg extendedExpNeg
    rfl
  rw [h]
  exact continuous_extendedExpNeg

lemma expNeg_nonneg (x : ℝ≥0∞) : 0 ≤ ENNReal.expNeg x := by
  unfold ENNReal.expNeg
  split_ifs <;> positivity

lemma expNeg_le_one (x : ℝ≥0∞) : ENNReal.expNeg x ≤ 1 := by
  unfold ENNReal.expNeg
  split_ifs
  · norm_num
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)

lemma expNeg_anti {a b : ℝ≥0∞} (h : a ≤ b) : ENNReal.expNeg b ≤ ENNReal.expNeg a := by
  unfold ENNReal.expNeg
  split_ifs with hb ha ha
  · exact le_rfl
  · exact (Real.exp_pos _).le
  · exact absurd (top_le_iff.mp (ha ▸ h)) hb
  · exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hb h))

lemma expNeg_ofReal_mul_coe {u : ℝ} (hu : 0 ≤ u) (x : ℝ≥0) :
    ENNReal.expNeg (ENNReal.ofReal u * (x : ℝ≥0∞)) = Real.exp (-u * x) := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hu]
  unfold ENNReal.expNeg
  simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (by positivity)]
  congr 1
  ring

lemma expNeg_zero : ENNReal.expNeg 0 = 1 := by
  unfold ENNReal.expNeg
  simp

section NonnegRow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Countable ι] {X : ι → Ω → ℝ≥0}

omit [Countable ι] in
lemma integrable_expNeg_comp {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Integrable (fun ω ↦ ENNReal.expNeg (f ω)) P :=
  Integrable.of_bound (continuous_expNeg.measurable.comp hf).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _)

omit [Countable ι] in
lemma integrable_exp_neg_mul {Y : Ω → ℝ≥0} (hY : Measurable Y) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun ω ↦ Real.exp (-u * Y ω)) P :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := NNReal.coe_nonneg (Y ω)
    exact Real.exp_le_one_iff.mpr (by nlinarith))

omit [Countable ι] in
lemma integral_exp_neg_mul_le_one {Y : Ω → ℝ≥0} (hY : Measurable Y) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp (-u * Y ω) ∂P ≤ 1 := by
  calc ∫ ω, Real.exp (-u * Y ω) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
        integral_mono (integrable_exp_neg_mul hY hu) (integrable_const _) fun ω ↦ by
          have := NNReal.coe_nonneg (Y ω)
          exact Real.exp_le_one_iff.mpr (by nlinarith)
    _ = 1 := by simp

omit [IsProbabilityMeasure P] [Countable ι] in
/-- Laplace transform of a finite partial row sum. -/
lemma integral_expNeg_finset (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun (fun j ω ↦ (X j ω : ℝ)) P) {u : ℝ} (hu : 0 ≤ u) (F : Finset ι) :
    ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑ j ∈ F, (X j ω : ℝ≥0∞)) ∂P =
      ∏ j ∈ F, ∫ ω, Real.exp (-u * X j ω) ∂P := by
  have hpt : ∀ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑ j ∈ F, (X j ω : ℝ≥0∞)) =
      Real.exp (-u * ∑ j ∈ F, (X j ω : ℝ)) := by
    intro ω
    rw [← ENNReal.ofNNReal_finsetSum, expNeg_ofReal_mul_coe hu, NNReal.coe_sum]
  simp_rw [hpt]
  have h := hind.mgf_sum (t := -u) (fun j ↦ (hX j).coe_nnreal_real) F
  simp only [mgf, Finset.sum_apply] at h
  exact h

/-- The Laplace transform of the row sum is at most each finite partial product. -/
lemma laplace_le_prod (hX : ∀ j, Measurable (X j)) (hind : iIndepFun (fun j ω ↦ (X j ω : ℝ)) P)
    {u : ℝ} (hu : 0 ≤ u) (F : Finset ι) :
    ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P ≤
      ∏ j ∈ F, ∫ ω, Real.exp (-u * X j ω) ∂P := by
  rw [← integral_expNeg_finset hX hind hu F]
  refine integral_mono
    (integrable_expNeg_comp ((Measurable.tsum fun j ↦ (hX j).coe_nnreal_ennreal).const_mul _))
    (integrable_expNeg_comp ((Finset.measurable_sum F fun j _ ↦
      (hX j).coe_nnreal_ennreal).const_mul _)) fun ω ↦ expNeg_anti ?_
  gcongr
  exact ENNReal.sum_le_tsum F

/-- The Laplace transform of the row sum is the limit of finite partial products. -/
lemma exists_prod_le_laplace_add (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun (fun j ω ↦ (X j ω : ℝ)) P) {u : ℝ} (hu : 0 ≤ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ι, ∏ j ∈ F, ∫ ω, Real.exp (-u * X j ω) ∂P ≤
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P + ε := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨∅, ?_⟩
    simp only [Finset.prod_empty, tsum_empty, mul_zero, expNeg_zero, integral_const,
      probReal_univ, smul_eq_mul, mul_one]
    linarith
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  have hFmono : Monotone fun k ↦ (Finset.range k).image f := fun a b hab ↦
    Finset.image_subset_image (Finset.range_mono hab)
  have hFcover : ∀ j, ∃ k, j ∈ (Finset.range k).image f := by
    intro j
    obtain ⟨k, rfl⟩ := hf j
    exact ⟨k + 1, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩
  have hFt : Tendsto (fun k ↦ (Finset.range k).image f) atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone hFmono hFcover
  have hlim : Tendsto (fun k ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal u *
      ∑ j ∈ (Finset.range k).image f, (X j ω : ℝ≥0∞)) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun k ↦ (integrable_expNeg_comp ((Finset.measurable_sum _ fun j _ ↦
        (hX j).coe_nnreal_ennreal).const_mul _)).aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
    · have h1 : Tendsto (fun k ↦ ∑ j ∈ (Finset.range k).image f, (X j ω : ℝ≥0∞)) atTop
          (𝓝 (∑' j, (X j ω : ℝ≥0∞))) := (ENNReal.summable.hasSum).comp hFt
      exact (continuous_expNeg.tendsto _).comp
        (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top))
  obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨(Finset.range k).image f, by rw [← integral_expNeg_finset hX hind hu]; exact hk.le⟩

/-- Logarithmic comparison of the Laplace transform of a countable row sum with the sum of the
deviations `1 - L_j` of the Laplace transforms of the terms, all at least `q > 0`. -/
lemma laplace_log_bounds (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun (fun j ω ↦ (X j ω : ℝ)) P) {u : ℝ} (hu : 0 ≤ u) {q : ℝ} (hq : 0 < q)
    (hL : ∀ j, q ≤ ∫ ω, Real.exp (-u * X j ω) ∂P)
    (hΛ : 0 < ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P) :
    Summable (fun j ↦ 1 - ∫ ω, Real.exp (-u * X j ω) ∂P) ∧
      ∑' j, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P) ≤
        -Real.log (∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P) ∧
      q * -Real.log (∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P) ≤
        ∑' j, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P) := by
  set Λ := ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P with hΛdef
  have hL1 : ∀ j, ∫ ω, Real.exp (-u * X j ω) ∂P ≤ 1 := fun j ↦
    integral_exp_neg_mul_le_one (hX j) hu
  have hLpos : ∀ j, 0 < ∫ ω, Real.exp (-u * X j ω) ∂P := fun j ↦ hq.trans_le (hL j)
  have hnn : 0 ≤ fun j ↦ 1 - ∫ ω, Real.exp (-u * X j ω) ∂P := fun j ↦ sub_nonneg.mpr (hL1 j)
  have hpart : ∀ F : Finset ι, ∑ j ∈ F, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P) ≤ -Real.log Λ := by
    intro F
    refine (sum_one_sub_le_neg_log_prod F _ fun j _ ↦ hLpos j).trans ?_
    have := Real.log_le_log hΛ (laplace_le_prod hX hind hu F)
    linarith
  have hsum : Summable (fun j ↦ 1 - ∫ ω, Real.exp (-u * X j ω) ∂P) := summable_of_sum_le hnn hpart
  refine ⟨hsum, Real.tsum_le_of_sum_le hnn hpart, ?_⟩
  set T := ∑' j, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P) with hT
  have hεbound : ∀ ε > 0, q * -Real.log (Λ + ε) ≤ T := by
    intro ε hε
    obtain ⟨F, hF⟩ := exists_prod_le_laplace_add hX hind hu hε (P := P)
    have hprodpos : 0 < ∏ j ∈ F, ∫ ω, Real.exp (-u * X j ω) ∂P :=
      Finset.prod_pos fun j _ ↦ hLpos j
    have h1 : -Real.log (Λ + ε) ≤ -Real.log (∏ j ∈ F, ∫ ω, Real.exp (-u * X j ω) ∂P) := by
      have := Real.log_le_log hprodpos hF
      linarith
    have h2 := neg_log_prod_le F _ hq (fun j _ ↦ hL j) (fun j _ ↦ hL1 j)
    rw [← Finset.sum_div] at h2
    have h3 : ∑ j ∈ F, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P) ≤ T :=
      hsum.sum_le_tsum F fun j _ ↦ hnn j
    have h4 : -Real.log (Λ + ε) ≤ T / q := by
      calc -Real.log (Λ + ε) ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ T / q := by gcongr
    rw [le_div_iff₀ hq] at h4
    linarith
  have hcont : Tendsto (fun ε ↦ q * -Real.log (Λ + ε)) (𝓝[>] 0) (𝓝 (q * -Real.log Λ)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ Λ + ε) (𝓝 0) (𝓝 Λ) := by
      simpa using (tendsto_const_nhds (x := Λ)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    have h2 := (((Real.continuousAt_log hΛ.ne').tendsto.comp h1).neg).const_mul q
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun ε hε ↦ hεbound ε hε)

/-- A summable sum of deviations bounds the Laplace transform of the row sum from below. -/
lemma exp_le_laplace (hX : ∀ j, Measurable (X j)) (hind : iIndepFun (fun j ω ↦ (X j ω : ℝ)) P)
    {u : ℝ} (hu : 0 ≤ u) {q : ℝ} (hq : 0 < q) (hL : ∀ j, q ≤ ∫ ω, Real.exp (-u * X j ω) ∂P)
    (hsum : Summable (fun j ↦ 1 - ∫ ω, Real.exp (-u * X j ω) ∂P)) :
    Real.exp (-(∑' j, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P)) / q) ≤
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (X j ω : ℝ≥0∞)) ∂P := by
  have hL1 : ∀ j, ∫ ω, Real.exp (-u * X j ω) ∂P ≤ 1 := fun j ↦
    integral_exp_neg_mul_le_one (hX j) hu
  have hLpos : ∀ j, 0 < ∫ ω, Real.exp (-u * X j ω) ∂P := fun j ↦ hq.trans_le (hL j)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, hF⟩ := exists_prod_le_laplace_add hX hind hu hε (P := P)
  refine le_trans ?_ hF
  have hprodpos : 0 < ∏ j ∈ F, ∫ ω, Real.exp (-u * X j ω) ∂P :=
    Finset.prod_pos fun j _ ↦ hLpos j
  have h2 := neg_log_prod_le F _ hq (fun j _ ↦ hL j) (fun j _ ↦ hL1 j)
  rw [← Finset.sum_div] at h2
  have h3 : ∑ j ∈ F, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P) ≤
      ∑' j, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P) :=
    hsum.sum_le_tsum F fun j _ ↦ sub_nonneg.mpr (hL1 j)
  rw [← Real.exp_log hprodpos]
  refine Real.exp_le_exp.mpr ?_
  have : (∑ j ∈ F, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P)) / q ≤
      (∑' j, (1 - ∫ ω, Real.exp (-u * X j ω) ∂P)) / q := div_le_div_of_nonneg_right h3 hq.le
  rw [neg_div]
  linarith

end NonnegRow

/-! ### Real-analytic helpers for nonnegative arrays -/

lemma one_sub_exp_neg_le (y : ℝ) : 1 - Real.exp (-y) ≤ y := by
  linarith [Real.one_sub_le_exp_neg y]

lemma one_sub_exp_neg_ge {y : ℝ} (hy : 0 ≤ y) : y - y ^ 2 / 2 ≤ 1 - Real.exp (-y) := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have hpos : 0 < 1 + y + y ^ 2 / 2 := by positivity
  have h2 : Real.exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + y + y ^ 2 / 2) ≤ 1 - y + y ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  linarith

lemma one_sub_exp_neg_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 1 - Real.exp (-y) := by
  have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  linarith

lemma one_sub_exp_neg_le_one (y : ℝ) : 1 - Real.exp (-y) ≤ 1 := by
  linarith [Real.exp_pos (-y)]

/-- Two-sided comparison `T ≤ M`, `(1 - δ) M ≤ T` for all small `δ` makes `M` and `T` have the
same limits. -/
lemma tendsto_iff_of_sandwich {M T : ℕ → ℝ} {l : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ᶠ n in atTop, T n ≤ M n ∧ (1 - δ) * M n ≤ T n) :
    Tendsto M atTop (𝓝 l) ↔ Tendsto T atTop (𝓝 l) := by
  have hK : 0 < |l| + 1 := by positivity
  constructor
  · intro hM
    rw [Metric.tendsto_nhds] at hM ⊢
    intro η hη
    have hδ : 0 < min (1 / 2) (η / (2 * (|l| + 1))) := lt_min (by norm_num) (by positivity)
    filter_upwards [h _ hδ (min_le_left _ _), hM (η / 2) (half_pos hη), hM 1 one_pos]
      with n hn hn1 hn2
    rw [Real.dist_eq] at hn1 hn2 ⊢
    have hMb : M n ≤ |l| + 1 := by linarith [(abs_lt.mp hn2).2, le_abs_self l]
    have hδM : min (1 / 2) (η / (2 * (|l| + 1))) * M n ≤ η / 2 := by
      by_cases hM0 : M n ≤ 0
      · nlinarith
      · calc min (1 / 2) (η / (2 * (|l| + 1))) * M n ≤ (η / (2 * (|l| + 1))) * (|l| + 1) :=
            mul_le_mul (min_le_right _ _) hMb (le_of_lt (not_le.mp hM0)) (by positivity)
          _ = η / 2 := by field_simp
    have := abs_lt.mp hn1
    rw [abs_lt]
    constructor <;> nlinarith [hn.1, hn.2]
  · intro hT
    rw [Metric.tendsto_nhds] at hT ⊢
    intro η hη
    have hδ : 0 < min (1 / 2) (η / (4 * (|l| + 1))) := lt_min (by norm_num) (by positivity)
    filter_upwards [h _ hδ (min_le_left _ _), hT (η / 2) (half_pos hη), hT 1 one_pos]
      with n hn hn1 hn2
    rw [Real.dist_eq] at hn1 hn2 ⊢
    have hTb : T n ≤ |l| + 1 := by linarith [(abs_lt.mp hn2).2, le_abs_self l]
    have hMb : M n ≤ 2 * (|l| + 1) := by
      have h1 := hn.2
      have h2 : (1 : ℝ) / 2 ≤ 1 - min (1 / 2) (η / (4 * (|l| + 1))) := by
        linarith [min_le_left (1 / 2 : ℝ) (η / (4 * (|l| + 1)))]
      by_cases hM0 : M n ≤ 0
      · linarith
      · nlinarith
    have hδM : min (1 / 2) (η / (4 * (|l| + 1))) * M n ≤ η / 2 := by
      by_cases hM0 : M n ≤ 0
      · nlinarith
      · calc min (1 / 2) (η / (4 * (|l| + 1))) * M n ≤ (η / (4 * (|l| + 1))) * (2 * (|l| + 1)) :=
            mul_le_mul (min_le_right _ _) hMb (le_of_lt (not_le.mp hM0)) (by positivity)
          _ = η / 2 := by field_simp; ring
    have := abs_lt.mp hn1
    rw [abs_lt]
    constructor <;> nlinarith [hn.1, hn.2]

/-- The inverse of `s ↦ exp (-s)` on `[0, ∞]`, extended by `⊤` on `(-∞, 0]`, as a map into
`EReal`. -/
noncomputable def logInvE (y : ℝ) : EReal := if y ≤ 0 then ⊤ else ((-Real.log y : ℝ) : EReal)

lemma continuous_logInvE : Continuous logInvE := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have h : (fun _ : ℝ ↦ (⊤ : EReal)) =ᶠ[𝓝 y] logInvE := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [logInvE, (Set.mem_Iio.mp hz).le]
    exact continuousAt_const.congr h
  · show Tendsto logInvE (𝓝 0) (𝓝 (logInvE 0))
    rw [show logInvE 0 = ⊤ by simp [logInvE], EReal.tendsto_nhds_top_iff_real]
    intro x
    filter_upwards [Iio_mem_nhds (Real.exp_pos (-x))] with z hz
    unfold logInvE
    split_ifs with h
    · exact EReal.coe_lt_top x
    · rw [not_le] at h
      have : Real.log z < -x := (Real.log_lt_iff_lt_exp h).mpr hz
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · have h : (fun z : ℝ ↦ ((-Real.log z : ℝ) : EReal)) =ᶠ[𝓝 y] logInvE := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      simp [logInvE, not_le.mpr (Set.mem_Ioi.mp hz)]
    exact (continuous_coe_real_ereal.continuousAt.comp (Real.continuousAt_log hy.ne').neg).congr h

lemma logInvE_expNeg (s : ℝ≥0∞) : logInvE (ENNReal.expNeg s) = (s : EReal) := by
  by_cases hs : s = ∞
  · subst hs
    simp [logInvE, ENNReal.expNeg_top]
  · lift s to ℝ≥0 using hs
    rw [ENNReal.expNeg_coe]
    unfold logInvE
    have hn : ¬ Real.exp (-(s : ℝ)) ≤ 0 := not_le.mpr (Real.exp_pos _)
    simp only [hn, ↓reduceIte]
    rw [Real.log_exp, neg_neg, EReal.coe_nnreal_eq_coe_real]

/-- The bounded continuous Laplace test function `x ↦ exp (-u x⁺)` on `EReal` (zero at `⊤`). -/
noncomputable def laplaceTestE (u : ℝ) : BoundedContinuousFunction EReal ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ ENNReal.expNeg (ENNReal.ofReal u * x.toENNReal),
      continuous_expNeg.comp ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
        EReal.continuous_toENNReal)⟩ 1 fun x y ↦ by
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [expNeg_nonneg (ENNReal.ofReal u * x.toENNReal),
        expNeg_le_one (ENNReal.ofReal u * x.toENNReal), expNeg_nonneg (ENNReal.ofReal u * y.toENNReal),
        expNeg_le_one (ENNReal.ofReal u * y.toENNReal)]

lemma laplaceTestE_apply (u : ℝ) (x : EReal) :
    laplaceTestE u x = ENNReal.expNeg (ENNReal.ofReal u * x.toENNReal) := rfl

/-- The bounded continuous test function `x ↦ 1 - exp (-(-x)⁺)` on `EReal`, which vanishes exactly
on `[0, ⊤]`. -/
noncomputable def negTestE : BoundedContinuousFunction EReal ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ 1 - ENNReal.expNeg ((-x).toENNReal),
      continuous_const.sub (continuous_expNeg.comp
        (EReal.continuous_toENNReal.comp continuous_neg))⟩ 1 fun x y ↦ by
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [expNeg_nonneg ((-x).toENNReal), expNeg_le_one ((-x).toENNReal),
        expNeg_nonneg ((-y).toENNReal), expNeg_le_one ((-y).toENNReal)]

lemma negTestE_apply (x : EReal) : negTestE x = 1 - ENNReal.expNeg ((-x).toENNReal) := rfl

lemma negTestE_nonneg (x : EReal) : 0 ≤ negTestE x := by
  rw [negTestE_apply]
  linarith [expNeg_le_one ((-x).toENNReal)]

lemma negTestE_eq_zero {x : EReal} (hx : 0 ≤ x) : negTestE x = 0 := by
  have h : -x ≤ 0 := EReal.neg_le.mpr (by simpa using hx)
  rw [negTestE_apply, EReal.toENNReal_of_nonpos h, expNeg_zero, sub_self]

lemma negTestE_coe_pos {x : ℝ} (hx : x < 0) : 0 < negTestE (x : EReal) := by
  rw [negTestE_apply, ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _),
    EReal.toReal_coe]
  have h : ENNReal.expNeg (ENNReal.ofReal (-x)) = Real.exp (-(-x)) := by
    unfold ENNReal.expNeg
    simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by linarith)]
  rw [h, neg_neg]
  linarith [Real.exp_lt_one_iff.mpr hx]

lemma expNeg_sq (x : ℝ≥0∞) : ENNReal.expNeg x ^ 2 = ENNReal.expNeg (ENNReal.ofReal 2 * x) := by
  by_cases hx : x = ∞
  · subst hx
    rw [ENNReal.mul_top (by simp), ENNReal.expNeg_top]
    norm_num
  · lift x to ℝ≥0 using hx
    rw [expNeg_ofReal_mul_coe (by norm_num), ENNReal.expNeg_coe, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- A two-sided comparison with vanishing errors gives convergence. -/
lemma tendsto_of_two_sided {a x : ℕ → ℝ} {l : ℝ} {e : ℝ → ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 l)) (he : ∀ δ > 0, Tendsto (e δ) atTop (𝓝 0))
    (hlow : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ᶠ n in atTop, (1 - δ) * x n - e δ n ≤ a n)
    (hup : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ᶠ n in atTop, (1 - δ) * a n ≤ x n + e δ n) :
    Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds] at hx ⊢
  intro η hη
  have hK : 0 < |l| + 2 := by positivity
  set δ := min (1 / 2) (η / (8 * (|l| + 2))) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1 / 2 := min_le_left _ _
  have hδη : δ * (|l| + 2) ≤ η / 8 := by
    calc δ * (|l| + 2) ≤ η / (8 * (|l| + 2)) * (|l| + 2) := by
          gcongr; exact min_le_right _ _
      _ = η / 8 := by field_simp
  have he' := Metric.tendsto_nhds.mp (he δ hδ) (η / 8) (by positivity)
  filter_upwards [hx (η / 8) (by positivity), he', hlow δ hδ hδ2, hup δ hδ hδ2] with n hxn hen hl hu
  rw [Real.dist_eq] at hxn hen ⊢
  rw [sub_zero] at hen
  have h1 := abs_lt.mp hxn
  have h2 := abs_lt.mp hen
  have hδl : δ * |l| ≤ η / 8 := by nlinarith [abs_nonneg l]
  have p1 : δ * (x n - l) ≤ δ * (η / 8) := mul_le_mul_of_nonneg_left h1.2.le hδ.le
  have p2 : δ * (-(η / 8)) ≤ δ * (x n - l) := mul_le_mul_of_nonneg_left h1.1.le hδ.le
  have p3 : δ * (η / 8) ≤ η / 16 := by nlinarith
  have p4 : δ * l ≤ δ * |l| := mul_le_mul_of_nonneg_left (le_abs_self l) hδ.le
  have p5 : δ * (-|l|) ≤ δ * l := mul_le_mul_of_nonneg_left (neg_abs_le l) hδ.le
  rw [abs_lt]
  constructor
  · nlinarith
  · by_cases hal : a n ≤ l
    · linarith
    · have hal' : 0 ≤ a n - l := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hδ2) hal']

/-! ### Nonnegative arrays with countable rows -/

section NonnegArray

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ≥0}

omit [∀ n, Countable (ι n)] in
/-- Nullness makes the Laplace deviations `1 - E exp (-u ξ_nj)` uniformly small. -/
lemma eventually_one_sub_laplace_le (hξ : ∀ n j, Measurable (ξ n j))
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    {u : ℝ} (hu : 0 ≤ u) :
    ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P ≤ δ := by
  intro δ hδ
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / (u + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hnull.eventually_lt_const hpos] with n hn j
  have hj : ∫⁻ ω, min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P ≤ ENNReal.ofReal (δ / (u + 1)) :=
    (le_iSup (fun j ↦ ∫⁻ ω, min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P) j).trans hn.le
  have hint : Integrable (fun ω ↦ 1 - Real.exp (-u * ξ n j ω)) P :=
    (integrable_const _).sub (integrable_exp_neg_mul (hξ n j) hu)
  have heq : 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P = ∫ ω, (1 - Real.exp (-u * ξ n j ω)) ∂P := by
    rw [integral_sub (integrable_const _) (integrable_exp_neg_mul (hξ n j) hu), integral_const]
    simp
  have hpt : ∀ ω, ENNReal.ofReal (1 - Real.exp (-u * ξ n j ω)) ≤
      ENNReal.ofReal (u + 1) * min ‖(ξ n j ω : ℝ)‖ₑ 1 := by
    intro ω
    have hx := NNReal.coe_nonneg (ξ n j ω)
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hx]
    by_cases h1 : (ξ n j ω : ℝ) ≤ 1
    · have hmin : min (ENNReal.ofReal (ξ n j ω)) 1 = ENNReal.ofReal (ξ n j ω) := by
        refine min_eq_left ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1
      rw [hmin, ← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      rw [neg_mul]
      nlinarith [one_sub_exp_neg_le (u * ξ n j ω)]
    · have hmin : min (ENNReal.ofReal (ξ n j ω)) 1 = 1 := by
        refine min_eq_right ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_of_lt (not_le.mp h1))
      rw [hmin, mul_one]
      apply ENNReal.ofReal_le_ofReal
      rw [neg_mul]
      linarith [one_sub_exp_neg_le_one (u * ξ n j ω)]
  have hm : Measurable fun ω ↦ min ‖(ξ n j ω : ℝ)‖ₑ 1 :=
    (hξ n j).coe_nnreal_real.enorm.min (measurable_const : Measurable fun _ : Ω ↦ (1 : ℝ≥0∞))
  have h2 : ENNReal.ofReal (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) ≤ ENNReal.ofReal δ := by
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ by
      simp only [Pi.zero_apply]
      rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hu (NNReal.coe_nonneg _)))]
    calc ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-u * ξ n j ω)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (u + 1) * min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (u + 1) * ∫⁻ ω, min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P := lintegral_const_mul _ hm
      _ ≤ ENNReal.ofReal (u + 1) * ENNReal.ofReal (δ / (u + 1)) := by gcongr
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (by linarith)]
          congr 1
          field_simp
  exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp h2

/-- If the Laplace transforms of the row sums converge to `ℓ > 0`, then the row sums of the Laplace
deviations converge to `-log ℓ`. -/
lemma tendsto_tsum_one_sub_laplace (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ (ξ n j ω : ℝ)) P) {u : ℝ} (hu : 0 ≤ u)
    (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P ≤ δ)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hΛ : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P)
      atTop (𝓝 ℓ)) :
    (∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) ∧
      Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P)) atTop
        (𝓝 (-Real.log ℓ)) := by
  have hΛpos := hΛ.eventually_const_lt hℓ
  constructor
  · filter_upwards [hΛpos, hsmall (1 / 2) (by norm_num)] with n hn hs
    exact (laplace_log_bounds (hξ n) (hind n) hu (q := 1 / 2) (by norm_num)
      (fun j ↦ by linarith [hs j]) hn).1
  · have hM : Tendsto (fun n ↦ -Real.log (∫ ω, ENNReal.expNeg (ENNReal.ofReal u *
        ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P)) atTop (𝓝 (-Real.log ℓ)) :=
      ((Real.continuousAt_log hℓ.ne').tendsto.comp hΛ).neg
    refine (tendsto_iff_of_sandwich ?_).mp hM
    intro δ hδ hδ2
    filter_upwards [hΛpos, hsmall δ hδ] with n hn hs
    have hb := laplace_log_bounds (hξ n) (hind n) hu (q := 1 - δ) (by linarith)
      (fun j ↦ by linarith [hs j]) hn
    exact ⟨hb.2.1, hb.2.2⟩

/-- If the row sums of the Laplace deviations converge to `s`, then the Laplace transforms of the
row sums converge to `exp (-s)`. -/
lemma tendsto_laplace_of_tendsto_tsum (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ (ξ n j ω : ℝ)) P) {u : ℝ} (hu : 0 ≤ u)
    (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P ≤ δ)
    (hsum : ∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) {s : ℝ}
    (hT : Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P)) atTop (𝓝 s)) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P)
      atTop (𝓝 (Real.exp (-s))) := by
  have hΛpos : ∀ᶠ n in atTop,
      0 < ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P := by
    filter_upwards [hsum, hsmall (1 / 2) (by norm_num)] with n hn hs
    exact (Real.exp_pos _).trans_le (exp_le_laplace (hξ n) (hind n) hu (q := 1 / 2)
      (by norm_num) (fun j ↦ by linarith [hs j]) hn)
  have hM : Tendsto (fun n ↦ -Real.log (∫ ω, ENNReal.expNeg (ENNReal.ofReal u *
      ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P)) atTop (𝓝 s) := by
    refine (tendsto_iff_of_sandwich ?_).mpr hT
    intro δ hδ hδ2
    filter_upwards [hΛpos, hsmall δ hδ] with n hn hs
    have hb := laplace_log_bounds (hξ n) (hind n) hu (q := 1 - δ) (by linarith)
      (fun j ↦ by linarith [hs j]) hn
    exact ⟨hb.2.1, hb.2.2⟩
  have := (Real.continuous_exp.tendsto _).comp hM.neg
  refine this.congr' ?_
  filter_upwards [hΛpos] with n hn
  simp [Real.exp_log hn]

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
lemma measurable_indicator_le_one {Y : Ω → ℝ≥0} (hY : Measurable Y) :
    Measurable fun ω ↦ {ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ≥0∞)) ω :=
  hY.coe_nnreal_ennreal.indicator (measurableSet_le hY measurable_const)

omit [∀ n, Countable (ι n)] in
lemma ofReal_one_sub_laplace_eq {Y : Ω → ℝ≥0} (hY : Measurable Y) {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (1 - ∫ ω, Real.exp (-u * Y ω) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-u * Y ω)) ∂P := by
  have hint : Integrable (fun ω ↦ 1 - Real.exp (-u * Y ω)) P :=
    (integrable_const _).sub (integrable_exp_neg_mul hY hu)
  have heq : 1 - ∫ ω, Real.exp (-u * Y ω) ∂P = ∫ ω, (1 - Real.exp (-u * Y ω)) ∂P := by
    rw [integral_sub (integrable_const _) (integrable_exp_neg_mul hY hu), integral_const]
    simp
  rw [heq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ by
    simp only [Pi.zero_apply]
    rw [neg_mul]; exact one_sub_exp_neg_nonneg (mul_nonneg hu (NNReal.coe_nonneg _)))]

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- `E(1 - exp (-u Y)) ≤ u E(Y; Y ≤ 1) + P{Y > 1}`. -/
lemma lintegral_one_sub_exp_le {Y : Ω → ℝ≥0} (hY : Measurable Y) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-u * Y ω)) ∂P ≤
      ENNReal.ofReal u * ∫⁻ ω, {ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ≥0∞)) ω ∂P +
        P {ω | 1 < (Y ω : ℝ)} := by
  have hS : MeasurableSet {ω | 1 < (Y ω : ℝ)} := measurableSet_lt measurable_const
    hY.coe_nnreal_real
  calc ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-u * Y ω)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal u * {ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ≥0∞)) ω +
          {ω | 1 < (Y ω : ℝ)}.indicator 1 ω) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases h1 : Y ω ≤ 1
        · have h1' : ¬ (1 < (Y ω : ℝ)) := not_lt.mpr (by exact_mod_cast h1)
          rw [Set.indicator_of_mem (show ω ∈ {ω | Y ω ≤ 1} from h1),
            Set.indicator_of_notMem (show ω ∉ {ω | 1 < (Y ω : ℝ)} from h1'), add_zero,
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hu]
          apply ENNReal.ofReal_le_ofReal
          rw [neg_mul]
          exact one_sub_exp_neg_le _
        · have h1' : 1 < (Y ω : ℝ) := by exact_mod_cast not_le.mp h1
          rw [Set.indicator_of_notMem (show ω ∉ {ω | Y ω ≤ 1} from h1),
            Set.indicator_of_mem (show ω ∈ {ω | 1 < (Y ω : ℝ)} from h1'), mul_zero, zero_add,
            Pi.one_apply]
          exact ENNReal.ofReal_le_one.mpr (by rw [neg_mul]; exact one_sub_exp_neg_le_one _)
    _ = _ := by
        rw [lintegral_add_left ((measurable_indicator_le_one hY).const_mul _),
          lintegral_const_mul _ (measurable_indicator_le_one hY), lintegral_indicator_one hS]

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- `u (1 - u δ / 2) E(Y; Y ≤ 1) ≤ E(1 - exp (-u Y)) + u P{Y > δ}`. -/
lemma lintegral_trunc_le {Y : Ω → ℝ≥0} (hY : Measurable Y) {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ)
    (huδ : u * δ ≤ 2) :
    ENNReal.ofReal (u * (1 - u * δ / 2)) *
        ∫⁻ ω, {ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ≥0∞)) ω ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-u * Y ω)) ∂P +
        ENNReal.ofReal u * P {ω | δ < (Y ω : ℝ)} := by
  have hS : MeasurableSet {ω | δ < (Y ω : ℝ)} := measurableSet_lt measurable_const
    hY.coe_nnreal_real
  have hc : 0 ≤ u * (1 - u * δ / 2) := mul_nonneg hu (by linarith)
  have hm1 : Measurable fun ω ↦ ENNReal.ofReal (1 - Real.exp (-u * Y ω)) := by
    fun_prop
  rw [← lintegral_const_mul _ (measurable_indicator_le_one hY), ← lintegral_indicator_one hS,
    ← lintegral_const_mul _ (measurable_one.indicator hS), ← lintegral_add_left hm1]
  refine lintegral_mono fun ω ↦ ?_
  have hx := NNReal.coe_nonneg (Y ω)
  by_cases h1 : Y ω ≤ 1
  · rw [Set.indicator_of_mem (show ω ∈ {ω | Y ω ≤ 1} from h1), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul hc]
    by_cases h2 : δ < (Y ω : ℝ)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | δ < (Y ω : ℝ)} from h2), Pi.one_apply, mul_one]
      refine le_add_left ?_
      apply ENNReal.ofReal_le_ofReal
      have h1' : (Y ω : ℝ) ≤ 1 := by exact_mod_cast h1
      have hc' : 0 ≤ 1 - u * δ / 2 := by linarith
      have hc'' : 1 - u * δ / 2 ≤ 1 := by nlinarith [mul_nonneg hu hδ.le]
      have e1 := mul_le_mul_of_nonneg_left h1' (mul_nonneg hu hc')
      have e2 := mul_le_mul_of_nonneg_left hc'' hu
      linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | δ < (Y ω : ℝ)} from h2), mul_zero, add_zero]
      apply ENNReal.ofReal_le_ofReal
      have h2' : (Y ω : ℝ) ≤ δ := not_lt.mp h2
      have := one_sub_exp_neg_ge (mul_nonneg hu hx)
      rw [neg_mul]
      nlinarith [mul_le_mul_of_nonneg_left h2' (mul_nonneg hu hx)]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | Y ω ≤ 1} from h1), mul_zero]
    exact zero_le

omit [∀ n, Countable (ι n)] in
/-- `Var(Y 1{Y ≤ 1}) ≤ δ E(Y; Y ≤ 1) + P{Y > δ}`. -/
lemma evariance_trunc_le {Y : Ω → ℝ≥0} (hY : Measurable Y) {δ : ℝ} (hδ : 0 < δ) :
    evariance ({ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ))) P ≤
      ENNReal.ofReal δ * ∫⁻ ω, {ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ≥0∞)) ω ∂P +
        P {ω | δ < (Y ω : ℝ)} := by
  have hS : MeasurableSet {ω | δ < (Y ω : ℝ)} := measurableSet_lt measurable_const
    hY.coe_nnreal_real
  set η : Ω → ℝ := {ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ)) with hηdef
  have hηm : Measurable η := hY.coe_nnreal_real.indicator (measurableSet_le hY measurable_const)
  have hηb : ∀ ω, 0 ≤ η ω ∧ η ω ≤ 1 := by
    intro ω
    by_cases h1 : Y ω ≤ 1
    · rw [hηdef, Set.indicator_of_mem (show ω ∈ {ω | Y ω ≤ 1} from h1)]
      exact ⟨NNReal.coe_nonneg _, by exact_mod_cast h1⟩
    · rw [hηdef, Set.indicator_of_notMem (show ω ∉ {ω | Y ω ≤ 1} from h1)]
      exact ⟨le_rfl, zero_le_one⟩
  have h2 : MemLp η 2 P := MemLp.of_bound hηm.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hηb ω).1]; exact (hηb ω).2)
  have hsq : Integrable (fun ω ↦ η ω ^ 2) P := h2.integrable_sq
  calc evariance η P = ENNReal.ofReal (variance η P) := h2.ofReal_variance_eq.symm
    _ ≤ ENNReal.ofReal (∫ ω, η ω ^ 2 ∂P) := by
        apply ENNReal.ofReal_le_ofReal
        have := variance_le_expectation_sq (μ := P) hηm.aestronglyMeasurable
        simpa using this
    _ = ∫⁻ ω, ENNReal.ofReal (η ω ^ 2) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun ω ↦ sq_nonneg (η ω))
    _ ≤ ∫⁻ ω, (ENNReal.ofReal δ * {ω | Y ω ≤ 1}.indicator (fun ω ↦ (Y ω : ℝ≥0∞)) ω +
          {ω | δ < (Y ω : ℝ)}.indicator 1 ω) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases h1 : Y ω ≤ 1
        · have hηω : η ω = (Y ω : ℝ) := by
            rw [hηdef, Set.indicator_of_mem (show ω ∈ {ω | Y ω ≤ 1} from h1)]
          rw [hηω, Set.indicator_of_mem (show ω ∈ {ω | Y ω ≤ 1} from h1),
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hδ.le]
          by_cases h2 : δ < (Y ω : ℝ)
          · rw [Set.indicator_of_mem (show ω ∈ {ω | δ < (Y ω : ℝ)} from h2), Pi.one_apply]
            refine le_add_left ?_
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            have h1' : (Y ω : ℝ) ≤ 1 := by exact_mod_cast h1
            nlinarith [NNReal.coe_nonneg (Y ω)]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | δ < (Y ω : ℝ)} from h2), add_zero]
            apply ENNReal.ofReal_le_ofReal
            have h2' : (Y ω : ℝ) ≤ δ := not_lt.mp h2
            nlinarith [NNReal.coe_nonneg (Y ω)]
        · have hηω : η ω = 0 := by
            rw [hηdef, Set.indicator_of_notMem (show ω ∉ {ω | Y ω ≤ 1} from h1)]
          rw [hηω]
          simp
    _ = _ := by
        rw [lintegral_add_left ((measurable_indicator_le_one hY).const_mul _),
          lintegral_const_mul _ (measurable_indicator_le_one hY), lintegral_indicator_one hS]

omit [∀ n, Countable (ι n)] in
/-- Markov bound for the tail: `(1 - e^{-ε})² P{Y > ε} ≤ 2 (1 - E e^{-Y}) - (1 - E e^{-2Y})`. -/
lemma measure_lt_le_laplace {Y : Ω → ℝ≥0} (hY : Measurable Y) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ((1 - Real.exp (-ε)) ^ 2) * P {ω | ε < (Y ω : ℝ)} ≤
      ENNReal.ofReal (2 * (1 - ∫ ω, Real.exp (-1 * Y ω) ∂P) -
        (1 - ∫ ω, Real.exp (-2 * Y ω) ∂P)) := by
  have hi1 := integrable_exp_neg_mul (P := P) hY zero_le_one
  have hi2 := integrable_exp_neg_mul (P := P) hY zero_le_two
  have hsqint : Integrable (fun ω ↦ (1 - Real.exp (-1 * Y ω)) ^ 2) P :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      have h1 := one_sub_exp_neg_nonneg (NNReal.coe_nonneg (Y ω))
      have h2 := one_sub_exp_neg_le_one (Y ω : ℝ)
      rw [neg_one_mul, abs_of_nonneg h1]
      nlinarith)
  have hid : ∫ ω, (1 - Real.exp (-1 * Y ω)) ^ 2 ∂P =
      2 * (1 - ∫ ω, Real.exp (-1 * Y ω) ∂P) - (1 - ∫ ω, Real.exp (-2 * Y ω) ∂P) := by
    have hpt : ∀ ω, (1 - Real.exp (-1 * Y ω)) ^ 2 =
        1 - 2 * Real.exp (-1 * Y ω) + Real.exp (-2 * Y ω) := by
      intro ω
      have : Real.exp (-2 * Y ω) = Real.exp (-1 * Y ω) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [this]
      ring
    simp_rw [hpt]
    have hi1' : Integrable (fun ω ↦ 2 * Real.exp (-1 * Y ω)) P := hi1.const_mul 2
    have hi3 : Integrable (fun ω ↦ 1 - 2 * Real.exp (-1 * Y ω)) P := (integrable_const _).sub hi1'
    rw [integral_add hi3 hi2, integral_sub (integrable_const _) hi1', integral_const_mul,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]
    ring
  have hS : {ω | ε < (Y ω : ℝ)} ⊆
      {ω | ENNReal.ofReal ((1 - Real.exp (-ε)) ^ 2) ≤
        ENNReal.ofReal ((1 - Real.exp (-1 * Y ω)) ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp (-(Y ω : ℝ)) ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (by linarith)
    have h2 := one_sub_exp_neg_nonneg hε.le
    rw [neg_one_mul]
    nlinarith
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P)
    (f := fun ω ↦ ENNReal.ofReal ((1 - Real.exp (-1 * Y ω)) ^ 2)) (by fun_prop)
    (ENNReal.ofReal ((1 - Real.exp (-ε)) ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hsqint (ae_of_all _ fun ω ↦ sq_nonneg _), hid] at hmk
  exact (mul_le_mul_of_nonneg_left (measure_mono hS) zero_le).trans hmk

omit [∀ n, Countable (ι n)] in
/-- `2 (1 - E e^{-Y}) - (1 - E e^{-2Y}) = E (1 - e^{-Y})² ≥ 0`. -/
lemma laplace_combo_nonneg {Y : Ω → ℝ≥0} (hY : Measurable Y) :
    0 ≤ 2 * (1 - ∫ ω, Real.exp (-1 * Y ω) ∂P) - (1 - ∫ ω, Real.exp (-2 * Y ω) ∂P) := by
  have hi1 := integrable_exp_neg_mul (P := P) hY zero_le_one
  have hi2 := integrable_exp_neg_mul (P := P) hY zero_le_two
  have hpt : ∀ ω, (1 - Real.exp (-1 * Y ω)) ^ 2 =
      1 - 2 * Real.exp (-1 * Y ω) + Real.exp (-2 * Y ω) := by
    intro ω
    have : Real.exp (-2 * Y ω) = Real.exp (-1 * Y ω) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  have hi1' : Integrable (fun ω ↦ 2 * Real.exp (-1 * Y ω)) P := hi1.const_mul 2
  have hi3 : Integrable (fun ω ↦ 1 - 2 * Real.exp (-1 * Y ω)) P := (integrable_const _).sub hi1'
  have h0 : 0 ≤ ∫ ω, (1 - 2 * Real.exp (-1 * Y ω) + Real.exp (-2 * Y ω)) ∂P := by
    refine integral_nonneg fun ω ↦ ?_
    rw [← hpt]
    exact sq_nonneg _
  rw [integral_add hi3 hi2, integral_sub (integrable_const _) hi1', integral_const_mul,
    integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, mul_one] at h0
  linarith

end NonnegArray

section GaussianNonneg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → ℝ≥0}

omit [IsProbabilityMeasure P'] in
/-- Integrals of bounded continuous functions of a Gaussian variable, viewed in `EReal`. -/
lemma integral_comp_coe_eq {Z : Ω' → ℝ} (hZ : Measurable Z) {b : ℝ} {c : ℝ≥0}
    (hZlaw : HasLaw Z (gaussianReal b c) P') (g : BoundedContinuousFunction EReal ℝ) :
    ∫ ω, g (Z ω : EReal) ∂P' = ∫ x, g (x : EReal) ∂(gaussianReal b c) := by
  rw [← hZlaw.map_eq]
  exact (integral_map hZ.aemeasurable
    (g.continuous.comp continuous_coe_real_ereal).aestronglyMeasurable).symm

omit [∀ n, Countable (ι n)] in
/-- The truncated means of a null array of nonnegative variables, row by row. -/
lemma row_bounds (hξ : ∀ n j, Measurable (ξ n j)) (n : ℕ) :
    (∀ {u : ℝ}, 0 ≤ u →
      ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) ≤
        ENNReal.ofReal u * (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
          (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) + ∑' j, P {ω | 1 < (ξ n j ω : ℝ)}) ∧
    (∀ {u δ : ℝ}, 0 ≤ u → 0 < δ → u * δ ≤ 2 →
      ENNReal.ofReal (u * (1 - u * δ / 2)) * (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
          (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≤
        ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) +
          ENNReal.ofReal u * ∑' j, P {ω | δ < (ξ n j ω : ℝ)}) ∧
    (∀ {δ : ℝ}, 0 < δ →
      ∑' j, evariance ({ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ))) P ≤
        ENNReal.ofReal δ * (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
          (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) + ∑' j, P {ω | δ < (ξ n j ω : ℝ)}) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ENNReal.ofReal ((1 - Real.exp (-ε)) ^ 2) * ∑' j, P {ω | ε < (ξ n j ω : ℝ)} ≤
        ∑' j, ENNReal.ofReal (2 * (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) -
          (1 - ∫ ω, Real.exp (-2 * ξ n j ω) ∂P))) := by
  refine ⟨fun {u} hu ↦ ?_, fun {u δ} hu hδ huδ ↦ ?_, fun {δ} hδ ↦ ?_, fun {ε} hε ↦ ?_⟩
  · calc ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P)
        = ∑' j, ∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-u * ξ n j ω)) ∂P := by
          congr 1; funext j; exact ofReal_one_sub_laplace_eq (hξ n j) hu
      _ ≤ ∑' j, (ENNReal.ofReal u * ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
          (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P + P {ω | 1 < (ξ n j ω : ℝ)}) :=
          ENNReal.tsum_le_tsum fun j ↦ lintegral_one_sub_exp_le (hξ n j) hu
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  · calc ENNReal.ofReal (u * (1 - u * δ / 2)) * (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
          (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P)
        = ∑' j, ENNReal.ofReal (u * (1 - u * δ / 2)) * ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
          (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P := by rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' j, (∫⁻ ω, ENNReal.ofReal (1 - Real.exp (-u * ξ n j ω)) ∂P +
          ENNReal.ofReal u * P {ω | δ < (ξ n j ω : ℝ)}) :=
          ENNReal.tsum_le_tsum fun j ↦ lintegral_trunc_le (hξ n j) hu hδ huδ
      _ = _ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
          congr 2
          funext j
          exact (ofReal_one_sub_laplace_eq (hξ n j) hu).symm
  · calc ∑' j, evariance ({ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ))) P
        ≤ ∑' j, (ENNReal.ofReal δ * ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
          (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P + P {ω | δ < (ξ n j ω : ℝ)}) :=
          ENNReal.tsum_le_tsum fun j ↦ evariance_trunc_le (hξ n j) hδ
      _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun j ↦ measure_lt_le_laplace (hξ n j) hε

lemma negTestE_le_one (x : EReal) : negTestE x ≤ 1 := by
  rw [negTestE_apply]
  linarith [expNeg_nonneg ((-x).toENNReal)]

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- A distributional limit in `EReal` of nonnegative variables that is `N(b, c)` must be the
degenerate law at some `b ≥ 0`. -/
lemma gaussian_limit_nonneg [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, Measurable (S n)) {Z : Ω' → ℝ} (hZ : Measurable Z) {b : ℝ} {c : ℝ≥0}
    (hZlaw : HasLaw Z (gaussianReal b c) P')
    (hconv : TendstoInDistribution (fun n ω ↦ ((S n ω : ℝ≥0∞) : EReal)) atTop
      (fun ω ↦ (Z ω : EReal)) (fun _ ↦ P) P') :
    c = 0 ∧ 0 ≤ b := by
  have hSE : ∀ n, AEMeasurable (fun ω ↦ ((S n ω : ℝ≥0∞) : EReal)) P := fun n ↦
    (measurable_coe_ennreal_ereal.comp (hS n)).aemeasurable
  have hZE : AEMeasurable (fun ω ↦ (Z ω : EReal)) P' :=
    (continuous_coe_real_ereal.measurable.comp hZ).aemeasurable
  have hint := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hSE hZE).mp hconv
    negTestE
  have hzero : ∀ n, ∫ ω, negTestE ((S n ω : ℝ≥0∞) : EReal) ∂P = 0 := by
    intro n
    have : ∀ x : ℝ≥0∞, negTestE (x : EReal) = 0 := fun x ↦
      negTestE_eq_zero (EReal.coe_ennreal_nonneg x)
    simp only [this, integral_zero]
  simp_rw [hzero] at hint
  have h0 := tendsto_nhds_unique tendsto_const_nhds hint
  rw [integral_comp_coe_eq hZ hZlaw] at h0
  have hintg : Integrable (fun x : ℝ ↦ negTestE (x : EReal)) (gaussianReal b c) :=
    Integrable.of_bound (negTestE.continuous.comp continuous_coe_real_ereal).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (negTestE_nonneg _)]
        exact negTestE_le_one _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ negTestE_nonneg _) hintg).mp h0.symm
  have hnn : ∀ᵐ x ∂gaussianReal b c, 0 ≤ x := hae.mono fun x hx ↦ by
    by_contra hlt
    exact (negTestE_coe_pos (not_le.mp hlt)).ne' hx
  have hmeas0 : gaussianReal b c {x | ¬ 0 ≤ x} = 0 := ae_iff.mp hnn
  have hc : c = 0 := by
    by_contra hc
    have hac := gaussianReal_absolutelyContinuous' b hc
    have h1 : volume {x : ℝ | ¬ 0 ≤ x} = 0 := hac hmeas0
    have hIio : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by
      ext x
      simp [not_le]
    rw [hIio, Real.volume_Iio] at h1
    exact ENNReal.top_ne_zero h1
  subst hc
  refine ⟨rfl, ?_⟩
  rw [gaussianReal_zero_var] at hmeas0
  by_contra hb
  have h1 : (Measure.dirac b) {x : ℝ | ¬ 0 ≤ x} = 1 := Measure.dirac_apply_of_mem hb
  rw [h1] at hmeas0
  exact one_ne_zero hmeas0

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Convergence in `EReal` to a degenerate Gaussian law gives convergence of the Laplace
transforms. -/
lemma tendsto_laplace_of_tendstoInDistribution [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, Measurable (S n)) {Z : Ω' → ℝ} (hZ : Measurable Z) {b : ℝ} (hb : 0 ≤ b)
    (hZlaw : HasLaw Z (gaussianReal b 0) P')
    (hconv : TendstoInDistribution (fun n ω ↦ ((S n ω : ℝ≥0∞) : EReal)) atTop
      (fun ω ↦ (Z ω : EReal)) (fun _ ↦ P) P') {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * S n ω) ∂P) atTop
      (𝓝 (Real.exp (-(u * b)))) := by
  have hSE : ∀ n, AEMeasurable (fun ω ↦ ((S n ω : ℝ≥0∞) : EReal)) P := fun n ↦
    (measurable_coe_ennreal_ereal.comp (hS n)).aemeasurable
  have hZE : AEMeasurable (fun ω ↦ (Z ω : EReal)) P' :=
    (continuous_coe_real_ereal.measurable.comp hZ).aemeasurable
  have hint := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hSE hZE).mp hconv
    (laplaceTestE u)
  have hR : ∫ ω, laplaceTestE u (Z ω : EReal) ∂P' = Real.exp (-(u * b)) := by
    rw [integral_comp_coe_eq hZ hZlaw, gaussianReal_zero_var, integral_dirac, laplaceTestE_apply,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top b), EReal.toReal_coe,
      ← ENNReal.ofReal_mul hu]
    unfold ENNReal.expNeg
    simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (mul_nonneg hu hb)]
  rw [hR] at hint
  have hL : ∀ n, ∫ ω, laplaceTestE u ((S n ω : ℝ≥0∞) : EReal) ∂P =
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal u * S n ω) ∂P := fun n ↦ by
    simp only [laplaceTestE_apply, EReal.toENNReal_coe]
  simp_rw [hL] at hint
  exact hint

omit [IsProbabilityMeasure P] [∀ n, Countable (ι n)] in
/-- Convergence of the Laplace transforms at `1` and `2` to those of `δ_b` gives convergence in
distribution in `EReal`. -/
lemma tendstoInDistribution_of_laplace [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ≥0∞}
    (hS : ∀ n, Measurable (S n)) {Z : Ω' → ℝ} (hZ : Measurable Z) {b : ℝ}
    (hZlaw : HasLaw Z (gaussianReal b 0) P')
    (h1 : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal 1 * S n ω) ∂P) atTop
      (𝓝 (Real.exp (-(1 * b)))))
    (h2 : Tendsto (fun n ↦ ∫ ω, ENNReal.expNeg (ENNReal.ofReal 2 * S n ω) ∂P) atTop
      (𝓝 (Real.exp (-(2 * b))))) :
    TendstoInDistribution (fun n ω ↦ ((S n ω : ℝ≥0∞) : EReal)) atTop
      (fun ω ↦ (Z ω : EReal)) (fun _ ↦ P) P' := by
  set y := Real.exp (-b) with hy
  have hYm : ∀ n, Measurable (fun ω ↦ ENNReal.expNeg (S n ω)) := fun n ↦
    continuous_expNeg.measurable.comp (hS n)
  have hY1 : ∀ n, Integrable (fun ω ↦ ENNReal.expNeg (ENNReal.ofReal 1 * S n ω)) P := fun n ↦
    integrable_expNeg_comp ((hS n).const_mul _)
  have hY2 : ∀ n, Integrable (fun ω ↦ ENNReal.expNeg (ENNReal.ofReal 2 * S n ω)) P := fun n ↦
    integrable_expNeg_comp ((hS n).const_mul _)
  have hmom : ∀ n, ∫ ω, (ENNReal.expNeg (S n ω) - y) ^ 2 ∂P =
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal 2 * S n ω) ∂P -
        2 * y * ∫ ω, ENNReal.expNeg (ENNReal.ofReal 1 * S n ω) ∂P + y ^ 2 := by
    intro n
    have hpt : ∀ ω, (ENNReal.expNeg (S n ω) - y) ^ 2 =
        ENNReal.expNeg (ENNReal.ofReal 2 * S n ω) -
          2 * y * ENNReal.expNeg (ENNReal.ofReal 1 * S n ω) + y ^ 2 := by
      intro ω
      rw [ENNReal.ofReal_one, one_mul, ← expNeg_sq]
      ring
    simp_rw [hpt]
    have hi1 : Integrable (fun ω ↦ 2 * y * ENNReal.expNeg (ENNReal.ofReal 1 * S n ω)) P :=
      (hY1 n).const_mul _
    have hi2 : Integrable (fun ω ↦ ENNReal.expNeg (ENNReal.ofReal 2 * S n ω) -
        2 * y * ENNReal.expNeg (ENNReal.ofReal 1 * S n ω)) P := (hY2 n).sub hi1
    rw [integral_add hi2 (integrable_const _), integral_sub (hY2 n) hi1, integral_const_mul,
      integral_const]
    simp
  have hL2 : Tendsto (fun n ↦ ∫ ω, (ENNReal.expNeg (S n ω) - y) ^ 2 ∂P) atTop (𝓝 0) := by
    simp_rw [hmom]
    have := (h2.sub (h1.const_mul (2 * y))).add_const (y ^ 2)
    convert this using 2
    have e1 : Real.exp (-(1 * b)) = y := by rw [one_mul]
    have e2 : Real.exp (-(2 * b)) = y ^ 2 := by
      rw [hy, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    ring
  have hTM : TendstoInMeasure P (fun n ω ↦ ENNReal.expNeg (S n ω)) atTop (fun _ ↦ y) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
    have hbound : ∀ n, P {ω | ε ≤ dist (ENNReal.expNeg (S n ω)) y} ≤
        ENNReal.ofReal (∫ ω, (ENNReal.expNeg (S n ω) - y) ^ 2 ∂P) / ENNReal.ofReal (ε ^ 2) := by
      intro n
      have hsqi : Integrable (fun ω ↦ (ENNReal.expNeg (S n ω) - y) ^ 2) P :=
        Integrable.of_bound (((hYm n).sub_const y).pow_const 2).aestronglyMeasurable
          ((1 + |y|) ^ 2) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            have h0 := expNeg_nonneg (S n ω)
            have h1 := expNeg_le_one (S n ω)
            have : |ENNReal.expNeg (S n ω) - y| ≤ 1 + |y| := by
              calc |ENNReal.expNeg (S n ω) - y| ≤ |ENNReal.expNeg (S n ω)| + |y| := abs_sub _ _
                _ ≤ 1 + |y| := by rw [abs_of_nonneg h0]; linarith
            exact pow_le_pow_left₀ (abs_nonneg _) this 2)
      rw [ENNReal.le_div_iff_mul_le (Or.inl hε2.ne') (Or.inl ENNReal.ofReal_ne_top),
        ofReal_integral_eq_lintegral_ofReal hsqi (ae_of_all _ fun ω ↦ sq_nonneg _), mul_comm]
      calc ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ dist (ENNReal.expNeg (S n ω)) y}
          ≤ ENNReal.ofReal (ε ^ 2) * P {ω | ENNReal.ofReal (ε ^ 2) ≤
              ENNReal.ofReal ((ENNReal.expNeg (S n ω) - y) ^ 2)} := by
            refine mul_le_mul_of_nonneg_left (measure_mono fun ω hω ↦ ?_) zero_le
            simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
            apply ENNReal.ofReal_le_ofReal
            rw [← sq_abs (ENNReal.expNeg (S n ω) - y)]
            exact pow_le_pow_left₀ hε.le hω 2
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((ENNReal.expNeg (S n ω) - y) ^ 2) ∂P :=
            mul_meas_ge_le_lintegral₀
              (ENNReal.measurable_ofReal.comp (((hYm n).sub_const y).pow_const 2)).aemeasurable _
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (ENNReal.expNeg (S n ω) - y) ^ 2 ∂P) /
        ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hL2) (Or.inr hε2.ne')
      rwa [ENNReal.ofReal_zero, ENNReal.zero_div] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n ↦ zero_le)
      hbound
  have hTD := (hTM.tendstoInDistribution fun n ↦ (hYm n).aemeasurable).continuous_comp
    continuous_logInvE
  have hTD' : TendstoInDistribution (fun n ω ↦ ((S n ω : ℝ≥0∞) : EReal)) atTop
      (fun _ ↦ (b : EReal)) (fun _ ↦ P) P := by
    refine hTD.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · simp only [Function.comp_apply]
      exact logInvE_expNeg _
    · simp only [Function.comp_apply]
      unfold logInvE
      have hn : ¬ y ≤ 0 := not_le.mpr (Real.exp_pos _)
      simp only [hn, ↓reduceIte]
      rw [hy, Real.log_exp, neg_neg]
  have hlaw : P.map (fun _ ↦ (b : EReal)) = P'.map (fun ω ↦ (Z ω : EReal)) := by
    rw [Measure.map_const, measure_univ, one_smul,
      show (fun ω ↦ (Z ω : EReal)) = Real.toEReal ∘ Z from rfl,
      ← Measure.map_map continuous_coe_real_ereal.measurable hZ, hZlaw.map_eq,
      gaussianReal_zero_var, Measure.map_dirac' continuous_coe_real_ereal.measurable]
  refine ⟨hTD'.forall_aemeasurable, (continuous_coe_real_ereal.measurable.comp hZ).aemeasurable,
    ?_⟩
  have h := hTD'.tendsto
  have heq : (⟨P.map (fun _ ↦ (b : EReal)), inferInstance⟩ : ProbabilityMeasure EReal) =
      ⟨P'.map (fun ω ↦ (Z ω : EReal)), inferInstance⟩ := Subtype.ext hlaw
  rw [heq] at h
  exact h

omit [∀ n, Countable (ι n)] in
lemma one_sub_laplace_nonneg (hξ : ∀ n j, Measurable (ξ n j)) {u : ℝ} (hu : 0 ≤ u) (n : ℕ)
    (j : ι n) : 0 ≤ 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P :=
  sub_nonneg.mpr (integral_exp_neg_mul_le_one (hξ n j) hu)

omit [∀ n, Countable (ι n)] in
/-- Condition (i) from the Laplace limits at `1` and `2`. -/
lemma tendsto_tail_of_laplace (hξ : ∀ n j, Measurable (ξ n j)) {b : ℝ}
    (hs1 : ∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P)
    (hs2 : ∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-2 * ξ n j ω) ∂P)
    (hT1 : Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P)) atTop (𝓝 (1 * b)))
    (hT2 : Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-2 * ξ n j ω) ∂P)) atTop (𝓝 (2 * b)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0) := by
  have hc : ENNReal.ofReal ((1 - Real.exp (-ε)) ^ 2) ≠ 0 := by
    have : 0 < 1 - Real.exp (-ε) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hR : Tendsto (fun n ↦ ∑' j, ENNReal.ofReal (2 * (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) -
      (1 - ∫ ω, Real.exp (-2 * ξ n j ω) ∂P))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (2 * ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) -
        ∑' j, (1 - ∫ ω, Real.exp (-2 * ξ n j ω) ∂P))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((hT1.const_mul 2).sub hT2)
      rwa [show 2 * (1 * b) - 2 * b = 0 by ring, ENNReal.ofReal_zero] at this
    refine hlim.congr' ?_
    filter_upwards [hs1, hs2] with n h1 h2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ laplace_combo_nonneg (hξ n j))
      ((h1.mul_left 2).sub h2), (h1.mul_left 2).tsum_sub h2, tsum_mul_left]
  have hdiv := ENNReal.Tendsto.div_const hR (Or.inr hc)
  rw [ENNReal.zero_div] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun n ↦ zero_le)
    fun n ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (row_bounds (P := P) hξ n).2.2.2 hε

omit [∀ n, Countable (ι n)] in
/-- Condition (ii), in real form, from the Laplace limit at `1` and condition (i). -/
lemma tendsto_trunc_mean_of_laplace (hξ : ∀ n j, Measurable (ξ n j)) {b : ℝ}
    (hs1 : ∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P)
    (hT1 : Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P)) atTop (𝓝 (1 * b)))
    (hi : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞) ∧
      Tendsto (fun n ↦ (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal) atTop (𝓝 b) := by
  have hGlt : ∀ δ > 0, ∀ᶠ n in atTop, ∑' j, P {ω | δ < (ξ n j ω : ℝ)} < 1 := fun δ hδ ↦
    (hi δ hδ).eventually_lt_const zero_lt_one
  have hofT : ∀ n, Summable (fun j ↦ 1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) →
      ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) =
        ENNReal.ofReal (∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P)) := fun n h ↦
    (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ one_sub_laplace_nonneg (P := P) hξ zero_le_one n j) h).symm
  have hfin : ∀ᶠ n in atTop, (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
      (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞ := by
    filter_upwards [hs1, hGlt 1 one_pos] with n h1 hg hB
    have hK2 := (row_bounds (P := P) hξ n).2.1 (u := 1) (δ := 1) zero_le_one one_pos (by norm_num)
    rw [hofT n h1, hB, ENNReal.mul_top (by norm_num)] at hK2
    refine (not_le.mpr ?_) hK2
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hg.trans ENNReal.one_lt_top)⟩
  refine ⟨hfin, ?_⟩
  have hT1' : Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P)) atTop (𝓝 b) := by
    simpa using hT1
  refine tendsto_of_two_sided (x := fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P))
    (e := fun δ n ↦ (∑' j, P {ω | 1 < (ξ n j ω : ℝ)}).toReal +
      (∑' j, P {ω | δ < (ξ n j ω : ℝ)}).toReal) hT1' (fun δ hδ ↦ ?_) (fun δ hδ hδ2 ↦ ?_)
    (fun δ hδ hδ2 ↦ ?_)
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hi 1 one_pos)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hi δ hδ)
    have := h1.add h2
    simpa using this
  · filter_upwards [hs1, hfin, hGlt 1 one_pos] with n h1 hf hg
    have hK1 := (row_bounds (P := P) hξ n).1 (u := 1) zero_le_one
    rw [hofT n h1, ENNReal.ofReal_one, one_mul] at hK1
    have hT0 : 0 ≤ ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) :=
      tsum_nonneg fun j ↦ one_sub_laplace_nonneg (P := P) hξ zero_le_one n j
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, (hg.trans ENNReal.one_lt_top).ne⟩) hK1
    rw [ENNReal.toReal_ofReal hT0, ENNReal.toReal_add hf (hg.trans ENNReal.one_lt_top).ne] at this
    have hpos : 0 ≤ (∑' j, P {ω | δ < (ξ n j ω : ℝ)}).toReal := ENNReal.toReal_nonneg
    nlinarith
  · filter_upwards [hs1, hfin, hGlt δ hδ] with n h1 hf hg
    have hK2 := (row_bounds (P := P) hξ n).2.1 (u := 1) (δ := δ) zero_le_one hδ (by linarith)
    rw [hofT n h1] at hK2
    simp only [ENNReal.ofReal_one, one_mul] at hK2
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      (hg.trans ENNReal.one_lt_top).ne⟩) hK2
    have hT0 : 0 ≤ ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) :=
      tsum_nonneg fun j ↦ one_sub_laplace_nonneg (P := P) hξ zero_le_one n j
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (hg.trans ENNReal.one_lt_top).ne,
      ENNReal.toReal_ofReal hT0] at this
    have hb0 : 0 ≤ (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal := ENNReal.toReal_nonneg
    have hp1 : 0 ≤ (∑' j, P {ω | 1 < (ξ n j ω : ℝ)}).toReal := ENNReal.toReal_nonneg
    nlinarith

omit [∀ n, Countable (ι n)] in
/-- Condition (iii) with `c = 0` from conditions (i) and (ii). -/
lemma tendsto_variance_zero (hξ : ∀ n j, Measurable (ξ n j)) {b : ℝ}
    (hfin : ∀ᶠ n in atTop, (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞)
    (hbn : Tendsto (fun n ↦ (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal) atTop (𝓝 b))
    (hi : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' j, evariance ({ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ))) P)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ∞
  · exact Eventually.of_forall fun n ↦ by rw [hεt]; exact le_top
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have hK : 0 < |b| + 1 := by positivity
  have hδ : 0 < ε.toReal / (2 * (|b| + 1)) := by positivity
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε.toReal / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hfin, hbn.eventually_lt_const (show b < |b| + 1 by linarith [le_abs_self b]),
    (hi _ hδ).eventually_lt_const hpos] with n hf hb hg
  have hK3 := (row_bounds (P := P) hξ n).2.2.1 hδ
  have hB : (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≤
      ENNReal.ofReal (|b| + 1) := by
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hb.le
  calc _ ≤ _ := hK3
    _ ≤ ENNReal.ofReal (ε.toReal / (2 * (|b| + 1))) * ENNReal.ofReal (|b| + 1) +
        ENNReal.ofReal (ε.toReal / 2) := by gcongr
    _ = ε := by
        rw [← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [show ε.toReal / (2 * (|b| + 1)) * (|b| + 1) + ε.toReal / 2 = ε.toReal by
          field_simp; ring]
        exact ENNReal.ofReal_toReal hεt

omit [∀ n, Countable (ι n)] in
/-- Laplace deviations from conditions (i) and (ii). -/
lemma tendsto_tsum_laplace_of_trunc (hξ : ∀ n j, Measurable (ξ n j)) {b : ℝ}
    (hfin : ∀ᶠ n in atTop, (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞)
    (hbn : Tendsto (fun n ↦ (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal) atTop (𝓝 b))
    (hi : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) :
    (∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) ∧
      Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P)) atTop (𝓝 (u * b)) := by
  have hGlt : ∀ δ > 0, ∀ᶠ n in atTop, ∑' j, P {ω | δ < (ξ n j ω : ℝ)} < 1 := fun δ hδ ↦
    (hi δ hδ).eventually_lt_const zero_lt_one
  have hnn := fun n j ↦ one_sub_laplace_nonneg (P := P) hξ hu.le n j
  have hsum : ∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P := by
    filter_upwards [hfin, hGlt 1 one_pos] with n hf hg
    have hK1 := (row_bounds (P := P) hξ n).1 hu.le
    have hne : ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf,
        (hg.trans ENNReal.one_lt_top).ne⟩) hK1
    exact (ENNReal.summable_toReal hne).congr fun j ↦ ENNReal.toReal_ofReal (hnn n j)
  have hofT : ∀ n, Summable (fun j ↦ 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) →
      ∑' j, ENNReal.ofReal (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) =
        ENNReal.ofReal (∑' j, (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P)) := fun n h ↦
    (ENNReal.ofReal_tsum_of_nonneg (hnn n) h).symm
  refine ⟨hsum, ?_⟩
  refine tendsto_of_two_sided (x := fun n ↦ u * (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
      (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal)
    (e := fun δ n ↦ (∑' j, P {ω | 1 < (ξ n j ω : ℝ)}).toReal +
      u * (∑' j, P {ω | 2 * δ / u < (ξ n j ω : ℝ)}).toReal) (hbn.const_mul u)
    (fun δ hδ ↦ ?_) (fun δ hδ hδ2 ↦ ?_) (fun δ hδ hδ2 ↦ ?_)
  · have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hi 1 one_pos)
    have h2 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hi (2 * δ / u) (by positivity))).const_mul u
    have := h1.add h2
    simpa using this
  · have hδ' : 0 < 2 * δ / u := by positivity
    have huδ : u * (2 * δ / u) ≤ 2 := by
      rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hu.ne', mul_one]
      linarith
    filter_upwards [hsum, hfin, hGlt _ hδ', hGlt 1 one_pos] with n h1 hf hg hg1
    have hK2 := (row_bounds (P := P) hξ n).2.1 hu.le hδ' huδ
    rw [hofT n h1] at hK2
    have hT0 : 0 ≤ ∑' j, (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) := tsum_nonneg (hnn n)
    have hc : u * (1 - u * (2 * δ / u) / 2) = u * (1 - δ) := by
      field_simp
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg.trans ENNReal.one_lt_top).ne⟩) hK2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by rw [hc]; nlinarith),
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hg.trans ENNReal.one_lt_top).ne),
      ENNReal.toReal_ofReal hT0, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le, hc] at this
    have hp1 : 0 ≤ (∑' j, P {ω | 1 < (ξ n j ω : ℝ)}).toReal := ENNReal.toReal_nonneg
    nlinarith
  · filter_upwards [hsum, hfin, hGlt 1 one_pos] with n h1 hf hg
    have hK1 := (row_bounds (P := P) hξ n).1 hu.le
    rw [hofT n h1] at hK1
    have hT0 : 0 ≤ ∑' j, (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) := tsum_nonneg (hnn n)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, (hg.trans ENNReal.one_lt_top).ne⟩) hK1
    rw [ENNReal.toReal_ofReal hT0, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
      (hg.trans ENNReal.one_lt_top).ne, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu.le] at this
    have hp2 : 0 ≤ (∑' j, P {ω | 2 * δ / u < (ξ n j ω : ℝ)}).toReal := ENNReal.toReal_nonneg
    nlinarith

/-- [kallenberg2021], Theorem 6.16, main equivalence for countable rows of nonnegative terms, in the
form of `Kallenberg.tendstoInDistribution_tsum_gaussian_iff`, with the fields of the null array. -/
theorem tendstoInDistribution_tsum_gaussian_iff_aux
    (hξ' : ∀ n j, Measurable (fun ω ↦ (ξ n j ω : ℝ)))
    (hind : ∀ n, iIndepFun (fun j ω ↦ (ξ n j ω : ℝ)) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    {b : ℝ} {c : ℝ≥0} {Z : Ω' → ℝ} (hZ : Measurable Z) (hZlaw : HasLaw Z (gaussianReal b c) P') :
    TendstoInDistribution (fun n ω ↦ ((∑' j, (ξ n j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) atTop
        (fun ω ↦ (Z ω : EReal)) (fun _ ↦ P) P' ↔
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) ∧
        Tendsto (fun n ↦ ((∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
            (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P : ℝ≥0∞) : EReal)) atTop (𝓝 (b : EReal)) ∧
        Tendsto (fun n ↦ ∑' j, evariance ({ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ))) P)
          atTop (𝓝 (c : ℝ≥0∞)) := by
  have hξ : ∀ n j, Measurable (ξ n j) := fun n j ↦ by simpa using (hξ' n j).real_toNNReal
  have hS : ∀ n, Measurable (fun ω ↦ ∑' j, (ξ n j ω : ℝ≥0∞)) := fun n ↦
    Measurable.tsum fun j ↦ (hξ n j).coe_nnreal_ennreal
  have hsmall : ∀ {u : ℝ}, 0 ≤ u →
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ j, 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P ≤ δ := fun hu ↦
    eventually_one_sub_laplace_le hξ hnull hu
  have hEReal : ∀ (hfin : ∀ᶠ n in atTop, (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
      (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞)
      (hbn : Tendsto (fun n ↦ (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal) atTop (𝓝 b)),
      Tendsto (fun n ↦ ((∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P : ℝ≥0∞) : EReal)) atTop (𝓝 (b : EReal)) := by
    intro hfin hbn
    refine ((continuous_coe_real_ereal.tendsto b).comp hbn).congr' ?_
    filter_upwards [hfin] with n hn
    exact EReal.coe_ennreal_toReal hn
  constructor
  · intro hconv
    obtain ⟨hc, hb⟩ := gaussian_limit_nonneg hS hZ hZlaw hconv
    subst hc
    have hTu : ∀ {u : ℝ}, 0 ≤ u →
        (∀ᶠ n in atTop, Summable fun j ↦ 1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P) ∧
          Tendsto (fun n ↦ ∑' j, (1 - ∫ ω, Real.exp (-u * ξ n j ω) ∂P)) atTop (𝓝 (u * b)) := by
      intro u hu
      have h := tendsto_tsum_one_sub_laplace hξ hind hu (hsmall hu) (Real.exp_pos _)
        (tendsto_laplace_of_tendstoInDistribution hS hZ hb hZlaw hconv hu)
      rwa [Real.log_exp, neg_neg] at h
    obtain ⟨hs1, hT1⟩ := hTu (u := 1) zero_le_one
    obtain ⟨hs2, hT2⟩ := hTu (u := 2) zero_le_two
    have hi : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0) :=
      fun ε hε ↦ tendsto_tail_of_laplace hξ hs1 hs2 hT1 hT2 hε
    obtain ⟨hfin, hbn⟩ := tendsto_trunc_mean_of_laplace hξ hs1 hT1 hi
    refine ⟨hi, hEReal hfin hbn, ?_⟩
    simpa using tendsto_variance_zero hξ hfin hbn hi
  · rintro ⟨hi, hii, hiii⟩
    have hfin : ∀ᶠ n in atTop, (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞ := by
      filter_upwards [hii.eventually_lt_const (EReal.coe_lt_top b)] with n hn h
      rw [h, EReal.coe_ennreal_top] at hn
      exact lt_irrefl _ hn
    have hbn : Tendsto (fun n ↦ (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal) atTop (𝓝 b) := by
      have := (EReal.tendsto_toReal (EReal.coe_ne_top b) (EReal.coe_ne_bot b)).comp hii
      simpa [Function.comp_def, EReal.toReal_coe_ennreal] using this
    have hc : c = 0 := by
      have := tendsto_nhds_unique hiii (tendsto_variance_zero hξ hfin hbn hi)
      exact_mod_cast this
    subst hc
    obtain ⟨hs1, hT1⟩ := tendsto_tsum_laplace_of_trunc hξ hfin hbn hi one_pos
    obtain ⟨hs2, hT2⟩ := tendsto_tsum_laplace_of_trunc hξ hfin hbn hi two_pos
    exact tendstoInDistribution_of_laplace hS hZ hZlaw
      (tendsto_laplace_of_tendsto_tsum hξ hind zero_le_one (hsmall zero_le_one) hs1 hT1)
      (tendsto_laplace_of_tendsto_tsum hξ hind zero_le_two (hsmall zero_le_two) hs2 hT2)

/-- Under tightness of the row sums (tail form) and condition (i), the truncated means are
eventually finite and bounded. -/
lemma exists_bound_trunc_mean (hξ : ∀ n j, Measurable (ξ n j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ (ξ n j ω : ℝ)) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    (htight : Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)})
      atTop (𝓝 0))
    (hi : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator
        (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞ ∧
      (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P).toReal ≤ C := by
  have hS : ∀ n, Measurable (fun ω ↦ ∑' j, (ξ n j ω : ℝ≥0∞)) := fun n ↦
    Measurable.tsum fun j ↦ (hξ n j).coe_nnreal_ennreal
  obtain ⟨r, hr, hr0⟩ := ((htight.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_ge_atTop 0)).exists
  have hP : ∀ n, P {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)} ≤ ENNReal.ofReal (1 / 2) :=
    fun n ↦ (le_iSup (fun n ↦ P {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)}) n).trans hr.le
  have hΛ : ∀ n, Real.exp (-r) / 2 ≤
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal 1 * ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P := by
    intro n
    have hset : MeasurableSet {ω | ∑' j, (ξ n j ω : ℝ≥0∞) ≤ ENNReal.ofReal r} :=
      measurableSet_le (hS n) measurable_const
    have hreal : P.real {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)} ≤ 1 / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by norm_num) (hP n)
    have hc : {ω | ∑' j, (ξ n j ω : ℝ≥0∞) ≤ ENNReal.ofReal r} =
        {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)}ᶜ := by
      ext ω
      simp [not_lt]
    calc Real.exp (-r) / 2
        ≤ Real.exp (-r) * P.real {ω | ∑' j, (ξ n j ω : ℝ≥0∞) ≤ ENNReal.ofReal r} := by
          rw [hc, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (hS n))]
          nlinarith [Real.exp_pos (-r)]
      _ = ∫ ω, {ω | ∑' j, (ξ n j ω : ℝ≥0∞) ≤ ENNReal.ofReal r}.indicator
          (fun _ ↦ Real.exp (-r)) ω ∂P := by
          rw [integral_indicator_const _ hset, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, ENNReal.expNeg (ENNReal.ofReal 1 * ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P := by
          refine integral_mono ((integrable_const _).indicator hset)
            (integrable_expNeg_comp ((hS n).const_mul _)) fun ω ↦ ?_
          by_cases h : ω ∈ {ω | ∑' j, (ξ n j ω : ℝ≥0∞) ≤ ENNReal.ofReal r}
          · rw [Set.indicator_of_mem h, ENNReal.ofReal_one, one_mul]
            have h1 := expNeg_anti (show ∑' j, (ξ n j ω : ℝ≥0∞) ≤ ENNReal.ofReal r from h)
            have h2 : ENNReal.expNeg (ENNReal.ofReal r) = Real.exp (-r) := by
              unfold ENNReal.expNeg
              simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
              rw [ENNReal.toReal_ofReal hr0]
            rw [h2] at h1
            exact h1
          · rw [Set.indicator_of_notMem h]
            exact expNeg_nonneg _
  have hpos : 0 < Real.exp (-r) / 2 := by positivity
  refine ⟨2 * (r + Real.log 2 + 1), ?_⟩
  filter_upwards [eventually_one_sub_laplace_le hξ hnull zero_le_one (1 / 2) (by norm_num),
    (hi 1 one_pos).eventually_lt_const zero_lt_one] with n hs hg
  have hlb := laplace_log_bounds (hξ n) (hind n) zero_le_one (q := 1 / 2) (by norm_num)
    (fun j ↦ by linarith [hs j]) (hpos.trans_le (hΛ n))
  have hlog : -Real.log (∫ ω, ENNReal.expNeg (ENNReal.ofReal 1 * ∑' j, (ξ n j ω : ℝ≥0∞)) ∂P) ≤
      r + Real.log 2 := by
    have := Real.log_le_log hpos (hΛ n)
    rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at this
    linarith
  have hT0 : 0 ≤ ∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P) :=
    tsum_nonneg fun j ↦ one_sub_laplace_nonneg (P := P) hξ zero_le_one n j
  have hK2 := (row_bounds (P := P) hξ n).2.1 (u := 1) (δ := 1) zero_le_one one_pos (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ one_sub_laplace_nonneg (P := P) hξ zero_le_one n j)
    hlb.1] at hK2
  simp only [ENNReal.ofReal_one, one_mul] at hK2
  have hRHS : ENNReal.ofReal (∑' j, (1 - ∫ ω, Real.exp (-1 * ξ n j ω) ∂P)) +
      ∑' j, P {ω | 1 < (ξ n j ω : ℝ)} ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, (hg.trans ENNReal.one_lt_top).ne⟩
  have hfin : (∑' j, ∫⁻ ω, {ω | ξ n j ω ≤ 1}.indicator (fun ω ↦ (ξ n j ω : ℝ≥0∞)) ω ∂P) ≠ ∞ := by
    intro hB
    rw [hB, ENNReal.mul_top (by norm_num)] at hK2
    exact hRHS (top_le_iff.mp hK2)
  refine ⟨hfin, ?_⟩
  have := ENNReal.toReal_mono hRHS hK2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (hg.trans ENNReal.one_lt_top).ne,
    ENNReal.toReal_ofReal hT0] at this
  have hg' : (∑' j, P {ω | 1 < (ξ n j ω : ℝ)}).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hg.le
    simpa using this
  linarith [hlb.2.1]

/-- [kallenberg2021], Theorem 6.16, tight sums for countable rows of nonnegative terms, in the form
of `Kallenberg.tendsto_tsum_measure_lt_iff_forall_limit_gaussian`, with the fields of the null
array. -/
theorem tendsto_tsum_measure_lt_iff_forall_limit_gaussian_aux
    (hξ' : ∀ n j, Measurable (fun ω ↦ (ξ n j ω : ℝ)))
    (hind : ∀ n, iIndepFun (fun j ω ↦ (ξ n j ω : ℝ)) P)
    (hnull : Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min ‖(ξ n j ω : ℝ)‖ₑ 1 ∂P) atTop (𝓝 0))
    (htight : Tendsto (fun r : ℝ ↦ ⨆ n, P {ω | ENNReal.ofReal r < ∑' j, (ξ n j ω : ℝ≥0∞)})
      atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑' j, P {ω | ε < (ξ n j ω : ℝ)}) atTop (𝓝 0)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ν : ProbabilityMeasure EReal,
        TendstoInDistribution (fun k ω ↦ ((∑' j, (ξ (φ k) j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) atTop id
          (fun _ ↦ P) (ν : Measure EReal) →
        ∃ (b : ℝ) (v : ℝ≥0),
          (ν : Measure EReal) = (gaussianReal b v).map (fun x : ℝ ↦ (x : EReal)) := by
  have hξ : ∀ n j, Measurable (ξ n j) := fun n j ↦ by simpa using (hξ' n j).real_toNNReal
  have hS : ∀ n, Measurable (fun ω ↦ ((∑' j, (ξ n j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) := fun n ↦
    measurable_coe_ennreal_ereal.comp (Measurable.tsum fun j ↦ (hξ n j).coe_nnreal_ennreal)
  constructor
  · intro hi φ hφ ν hconv
    obtain ⟨C, hC⟩ := exists_bound_trunc_mean hξ hind hnull htight hi
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have hev := hφ.tendsto_atTop.eventually hC
    obtain ⟨b₀, hb₀, ψ, hψ, hψb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max C 0)).tendsto_subseq
      (x := fun k ↦ min (∑' j, ∫⁻ ω, {ω | ξ (φ k) j ω ≤ 1}.indicator
        (fun ω ↦ (ξ (φ k) j ω : ℝ≥0∞)) ω ∂P).toReal (max C 0))
      (fun k ↦ ⟨le_min ENNReal.toReal_nonneg hC0, min_le_right _ _⟩)
    have hfin : ∀ᶠ k in atTop, (∑' j, ∫⁻ ω, {ω | ξ (φ (ψ k)) j ω ≤ 1}.indicator
        (fun ω ↦ (ξ (φ (ψ k)) j ω : ℝ≥0∞)) ω ∂P) ≠ ∞ :=
      (hψ.tendsto_atTop.eventually hev).mono fun k hk ↦ hk.1
    have hbn : Tendsto (fun k ↦ (∑' j, ∫⁻ ω, {ω | ξ (φ (ψ k)) j ω ≤ 1}.indicator
        (fun ω ↦ (ξ (φ (ψ k)) j ω : ℝ≥0∞)) ω ∂P).toReal) atTop (𝓝 b₀) := by
      refine hψb.congr' ?_
      filter_upwards [hψ.tendsto_atTop.eventually hev] with k hk
      simp only [Function.comp_apply]
      exact min_eq_left (hk.2.trans (le_max_left _ _))
    have hi' : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ ∑' j, P {ω | ε < (ξ (φ (ψ k)) j ω : ℝ)})
        atTop (𝓝 0) := fun ε hε ↦ (hi ε hε).comp (hφ.comp hψ).tendsto_atTop
    have hξψ : ∀ k j, Measurable (ξ (φ (ψ k)) j) := fun k j ↦ hξ _ j
    have hii : Tendsto (fun k ↦ ((∑' j, ∫⁻ ω, {ω | ξ (φ (ψ k)) j ω ≤ 1}.indicator
        (fun ω ↦ (ξ (φ (ψ k)) j ω : ℝ≥0∞)) ω ∂P : ℝ≥0∞) : EReal)) atTop (𝓝 (b₀ : EReal)) := by
      refine ((continuous_coe_real_ereal.tendsto b₀).comp hbn).congr' ?_
      filter_upwards [hfin] with k hk
      exact EReal.coe_ennreal_toReal hk
    have hiii := tendsto_variance_zero hξψ hfin hbn hi'
    have hconvG := (tendstoInDistribution_tsum_gaussian_iff_aux
      (ξ := fun k ↦ ξ (φ (ψ k))) (fun k j ↦ hξ' _ j) (fun k ↦ hind _)
      (hnull.comp (hφ.comp hψ).tendsto_atTop) (b := b₀) (c := 0) (Z := id) measurable_id
      HasLaw.id).mpr ⟨hi', hii, by simpa using hiii⟩
    have hconvν : TendstoInDistribution (fun k ω ↦ ((∑' j, (ξ (φ (ψ k)) j ω : ℝ≥0∞) : ℝ≥0∞) :
        EReal)) atTop id (fun _ ↦ P) (ν : Measure EReal) :=
      ⟨fun k ↦ (hS _).aemeasurable, measurable_id.aemeasurable,
        hconv.tendsto.comp hψ.tendsto_atTop⟩
    have huniq := tendstoInDistribution_unique _ hconvν hconvG
    rw [Measure.map_id] at huniq
    exact ⟨b₀, 0, huniq⟩
  · intro hlim ε hε
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨φ1, hφ1, hφ1'⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
    let μ : ℕ → ProbabilityMeasure EReal := fun k ↦
      ⟨P.map (fun ω ↦ ((∑' j, (ξ (ns (φ1 k)) j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)), inferInstance⟩
    obtain ⟨ν, -, φ2, hφ2, hν⟩ :=
      (isCompact_univ (X := ProbabilityMeasure EReal)).isSeqCompact fun k ↦ Set.mem_univ (μ k)
    have hid : (⟨(ν : Measure EReal).map id, inferInstance⟩ : ProbabilityMeasure EReal) = ν :=
      Subtype.ext Measure.map_id
    have hconv : TendstoInDistribution
        (fun k ω ↦ ((∑' j, (ξ ((ns ∘ φ1) (φ2 k)) j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) atTop id
        (fun _ ↦ P) (ν : Measure EReal) := by
      refine ⟨fun k ↦ (hS _).aemeasurable, measurable_id.aemeasurable, ?_⟩
      rw [hid]
      exact hν
    obtain ⟨b, v, hbv⟩ := hlim ((ns ∘ φ1) ∘ φ2) (hφ1'.comp hφ2) ν hconv
    have hconv' : TendstoInDistribution
        (fun k ω ↦ ((∑' j, (ξ ((ns ∘ φ1) (φ2 k)) j ω : ℝ≥0∞) : ℝ≥0∞) : EReal)) atTop
        (fun x : ℝ ↦ ((id x : ℝ) : EReal)) (fun _ ↦ P) (gaussianReal b v) := by
      refine ⟨fun k ↦ (hS _).aemeasurable,
        (continuous_coe_real_ereal.measurable.comp measurable_id).aemeasurable, ?_⟩
      have h := hconv.tendsto
      have heq : (⟨(ν : Measure EReal).map id, inferInstance⟩ : ProbabilityMeasure EReal) =
          ⟨(gaussianReal b v).map (fun x : ℝ ↦ ((id x : ℝ) : EReal)), inferInstance⟩ :=
        Subtype.ext (by
          show (ν : Measure EReal).map id =
            (gaussianReal b v).map (fun x : ℝ ↦ ((id x : ℝ) : EReal))
          rw [Measure.map_id, hbv]
          rfl)
      rw [heq] at h
      exact h
    have hmain := (tendstoInDistribution_tsum_gaussian_iff_aux
      (ξ := fun k ↦ ξ ((ns ∘ φ1) (φ2 k))) (fun k j ↦ hξ' _ j) (fun k ↦ hind _)
      (hnull.comp (hφ1'.comp hφ2).tendsto_atTop) measurable_id HasLaw.id).mp hconv'
    exact ⟨φ1 ∘ φ2, hmain.1 ε hε⟩

end GaussianNonneg

end Kallenberg.Internal.LimitTheorems.Lind
