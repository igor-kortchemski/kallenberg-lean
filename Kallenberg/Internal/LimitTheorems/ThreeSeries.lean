/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Auxiliary results ([kallenberg2021], 5.17, 5.18)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Series`. -/

set_option linter.style.longFile 1700

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Pointwise

namespace Kallenberg.Internal.LimitTheorems.ThreeSeries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Elementary facts -/

/-- If two real sequences agree eventually, convergence of the ordered partial sums transfers. -/
theorem exists_tendsto_sum_range_of_eventuallyEq {a b : ℕ → ℝ}
    (hab : ∀ᶠ k in atTop, a k = b k)
    (hb : ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), b k) atTop (𝓝 s)) :
    ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 s) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hab
  obtain ⟨s, hs⟩ := hb
  refine ⟨s + ∑ k ∈ Finset.range K, (a k - b k), ?_⟩
  have heq : ∀ᶠ n in atTop, ∑ k ∈ Finset.range (n + 1), b k +
      ∑ k ∈ Finset.range K, (a k - b k) = ∑ k ∈ Finset.range (n + 1), a k := by
    filter_upwards [eventually_ge_atTop K] with n hn
    have hsub : Finset.range K ⊆ Finset.range (n + 1) :=
      Finset.range_subset_range.mpr (by omega)
    have h0 : ∑ k ∈ Finset.range K, (a k - b k) =
        ∑ k ∈ Finset.range (n + 1), (a k - b k) := by
      refine Finset.sum_subset hsub fun k _ hkK ↦ ?_
      have hk : K ≤ k := by simpa using hkK
      simp [hK k hk]
    rw [h0, Finset.sum_sub_distrib]
    ring
  exact (hs.add tendsto_const_nhds).congr' heq

/-- The sum of two ordered convergent series converges. -/
theorem exists_tendsto_sum_range_add {a b : ℕ → ℝ}
    (ha : ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k) atTop (𝓝 s))
    (hb : ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), b k) atTop (𝓝 s)) :
    ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), (a k + b k)) atTop (𝓝 s) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  exact ⟨s + t, by simpa only [Finset.sum_add_distrib] using hs.add ht⟩

/-- `exp (-x) ≤ 1 - x / 2` on `[0, 1]`. -/
theorem exp_neg_le_one_sub_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have hx := Real.add_one_le_exp x
  have hprod : 1 ≤ Real.exp x * (1 - x / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : (0 : ℝ) ≤ 1 - x / 2),
      mul_nonneg h0 (sub_nonneg.mpr h1)]
  calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-x) * (Real.exp x * (1 - x / 2)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = 1 - x / 2 := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Truncation at absolute value one, written as a composition. -/
theorem indicator_abs_le_one_eq_comp (ξ : Ω → ℝ) :
    {ω | |ξ ω| ≤ 1}.indicator ξ = ({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ := by
  ext ω
  simp [Set.indicator_apply]

/-- Measurability of the truncation map. -/
theorem measurable_indicator_abs_le_one :
    Measurable ({x : ℝ | |x| ≤ 1}.indicator (id : ℝ → ℝ)) :=
  measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)

/-- Bound on the truncation map. -/
theorem abs_indicator_abs_le_one_le (x : ℝ) :
    |{x : ℝ | |x| ≤ 1}.indicator (id : ℝ → ℝ) x| ≤ 1 := by
  by_cases h : |x| ≤ 1
  · simp [h]
  · simp [h]

/-- The square of the truncation is bounded by the truncated square. -/
theorem sq_indicator_abs_le_one_le_min (x : ℝ) :
    ({x : ℝ | |x| ≤ 1}.indicator (id : ℝ → ℝ) x) ^ 2 ≤ min (x ^ 2) 1 := by
  by_cases h : |x| ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    simp [h]
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ite_false]
    exact le_min (by nlinarith [sq_nonneg x]) (by norm_num)

/-- Markov-type bound: the probability that `|ξ| > 1` is at most `E (ξ² ∧ 1)`. -/
theorem measure_one_lt_abs_le_ofReal_integral_min [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) :
    P {ω | 1 < |ξ ω|} ≤ ENNReal.ofReal (∫ ω, min (ξ ω ^ 2) 1 ∂P) := by
  have hs : MeasurableSet {ω | 1 < |ξ ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hξ)
  have hint : Integrable (fun ω ↦ min (ξ ω ^ 2) 1) P :=
    Integrable.of_mem_Icc 0 1 ((hξ.pow_const 2).min measurable_const).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩)
  calc P {ω | 1 < |ξ ω|} = ∫⁻ ω, {ω | 1 < |ξ ω|}.indicator 1 ω ∂P :=
        (lintegral_indicator_one hs).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (min (ξ ω ^ 2) 1) ∂P := lintegral_mono fun ω ↦ by
        by_cases h : 1 < |ξ ω|
        · have hx2 : 1 ≤ ξ ω ^ 2 := by nlinarith [sq_abs (ξ ω), abs_nonneg (ξ ω)]
          simp [h, min_eq_right hx2]
        · simp [h]
    _ = ENNReal.ofReal (∫ ω, min (ξ ω ^ 2) 1 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun ω ↦ le_min (sq_nonneg _) zero_le_one)).symm

/-- The variance of the truncation at one is at most `E (ξ² ∧ 1)`. -/
theorem variance_indicator_abs_le_one_le_integral_min [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) :
    variance ({ω | |ξ ω| ≤ 1}.indicator ξ) P ≤ ∫ ω, min (ξ ω ^ 2) 1 ∂P := by
  have hint : Integrable (fun ω ↦ min (ξ ω ^ 2) 1) P :=
    Integrable.of_mem_Icc 0 1 ((hξ.pow_const 2).min measurable_const).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩)
  rw [indicator_abs_le_one_eq_comp]
  refine (variance_le_expectation_sq
    (measurable_indicator_abs_le_one.comp hξ).aestronglyMeasurable).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _) hint
    (Eventually.of_forall fun ω ↦ ?_)
  exact sq_indicator_abs_le_one_le_min (ξ ω)

/-- Under symmetry, the truncation at one has mean zero. -/
theorem integral_indicator_abs_le_one_eq_zero_of_identDistrib_neg [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} (hsymm : IdentDistrib ξ (fun ω ↦ -ξ ω) P P) :
    ∫ ω, {ω | |ξ ω| ≤ 1}.indicator ξ ω ∂P = 0 := by
  rw [indicator_abs_le_one_eq_comp]
  have hodd : ∀ x : ℝ, {x : ℝ | |x| ≤ 1}.indicator id (-x) =
      -({x : ℝ | |x| ≤ 1}.indicator id x) := fun x ↦ by
    by_cases h : |x| ≤ 1
    · simp [h]
    · simp [h]
  have h1 : ∫ ω, (({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ) ω ∂P =
      ∫ ω, (({x : ℝ | |x| ≤ 1}.indicator id) ∘ fun ω ↦ -ξ ω) ω ∂P :=
    (hsymm.comp measurable_indicator_abs_le_one).integral_eq
  have h2 : ∫ ω, (({x : ℝ | |x| ≤ 1}.indicator id) ∘ fun ω ↦ -ξ ω) ω ∂P =
      -∫ ω, (({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ) ω ∂P := by
    simp only [Function.comp_apply, hodd]
    exact integral_neg _
  linarith

/-! ### The variance criterion -/

/-- The variance criterion: independent centered square-integrable variables with summable
variances have almost surely convergent ordered partial sums (proved through the martingale
convergence theorem). -/
theorem ae_exists_tendsto_sum_of_summable_variance [IsProbabilityMeasure P]
    {η : ℕ → Ω → ℝ} (hη : ∀ n, Measurable (η n)) (hind : iIndepFun η P)
    (hL2 : ∀ n, MemLp (η n) 2 P) (hmean : ∀ n, ∫ ω, η n ω ∂P = 0)
    (hvar : Summable fun n ↦ variance (η n) P) :
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), η k ω) atTop (𝓝 s) := by
  have hsm : ∀ n, StronglyMeasurable (η n) := fun n ↦ (hη n).stronglyMeasurable
  let ℱ : Filtration ℕ mΩ := Filtration.natural η hsm
  let f : ℕ → Ω → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), η k
  have hf_apply : ∀ n ω, f n ω = ∑ k ∈ Finset.range (n + 1), η k ω := fun n ω ↦ by
    simp [f, Finset.sum_apply]
  have hadapt : StronglyAdapted ℱ f := by
    intro n
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    exact (Filtration.stronglyAdapted_natural hsm k).mono
      (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  have hL2S : ∀ n, MemLp (f n) 2 P := fun n ↦ memLp_finsetSum' _ fun k _ ↦ hL2 k
  have hint : ∀ n, Integrable (f n) P := fun n ↦ (hL2S n).integrable one_le_two
  have hmart : Martingale f ℱ P := by
    refine martingale_of_condExp_sub_eq_zero_nat hadapt hint fun n ↦ ?_
    have hsub : f (n + 1) - f n = η (n + 1) := by
      simp only [f, Finset.sum_range_succ _ (n + 1)]
      abel
    rw [hsub]
    filter_upwards [hind.condExp_natural_ae_eq_of_lt hsm (Nat.lt_succ_self n)] with ω hω
    rw [hω, hmean]
    rfl
  set V := ∑' n, variance (η n) P
  have hvarS : ∀ n, variance (f n) P ≤ V := by
    intro n
    have : variance (f n) P = ∑ k ∈ Finset.range (n + 1), variance (η k) P :=
      IndepFun.variance_sum (fun k _ ↦ hL2 k) (fun i _ j _ hij ↦ hind.indepFun hij)
    rw [this]
    exact hvar.sum_le_tsum _ (fun k _ ↦ variance_nonneg _ _)
  have hmeanS : ∀ n, ∫ ω, f n ω ∂P = 0 := by
    intro n
    simp_rw [hf_apply]
    rw [integral_finsetSum _ fun k _ ↦ (hL2 k).integrable one_le_two]
    simp [hmean]
  have hbdd : ∀ n, eLpNorm (f n) 1 P ≤ ((1 + V).toNNReal : ℝ≥0∞) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm (hint n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hint n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ ω, ‖f n ω‖ ∂P ≤ ∫ ω, (1 + f n ω ^ 2) ∂P := by
      refine integral_mono (hint n).norm ((integrable_const 1).add (hL2S n).integrable_sq)
        fun ω ↦ ?_
      simp only [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f n ω| - 1), sq_abs (f n ω), abs_nonneg (f n ω)]
    have h2 : ∫ ω, (1 + f n ω ^ 2) ∂P = 1 + variance (f n) P := by
      rw [integral_add (integrable_const 1) (hL2S n).integrable_sq,
        variance_eq_integral (hint n).aemeasurable, hmeanS n]
      simp
    linarith [hvarS n]
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hbdd] with ω hω
  simpa [hf_apply] using hω

/-- Truncation at one: summable tail probabilities and summable variances of the truncations
give almost sure convergence of the series centered by the truncated means. -/
theorem ae_exists_tendsto_sum_sub_truncMean [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (htail : (∑' n, P {ω | 1 < |ξ n ω|}) ≠ ∞)
    (hvar : Summable fun n ↦ variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P) :
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (ξ k ω - ∫ ω', {ω | |ξ k ω| ≤ 1}.indicator (ξ k) ω' ∂P)) atTop (𝓝 s) := by
  set τ : ℝ → ℝ := {x : ℝ | |x| ≤ 1}.indicator id with hτ
  set m : ℕ → ℝ := fun n ↦ ∫ ω', {ω | |ξ n ω| ≤ 1}.indicator (ξ n) ω' ∂P with hm
  have hτm : Measurable τ := measurable_indicator_abs_le_one
  have htrunc : ∀ n, {ω | |ξ n ω| ≤ 1}.indicator (ξ n) = τ ∘ ξ n :=
    fun n ↦ indicator_abs_le_one_eq_comp (ξ n)
  let η : ℕ → Ω → ℝ := fun n ↦ (fun x ↦ τ x - m n) ∘ ξ n
  have hη_apply : ∀ n ω, η n ω = τ (ξ n ω) - m n := fun n ω ↦ rfl
  have hηm : ∀ n, Measurable (η n) := fun n ↦ (hτm.sub_const _).comp (hξ n)
  have hηind : iIndepFun η P := hind.comp _ fun n ↦ hτm.sub_const _
  have hτξ_int : ∀ n, Integrable (fun ω ↦ τ (ξ n ω)) P := fun n ↦
    Integrable.of_bound (hτm.comp (hξ n)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_indicator_abs_le_one_le (ξ n ω))
  have hηL2 : ∀ n, MemLp (η n) 2 P := fun n ↦
    MemLp.of_bound (hηm n).aestronglyMeasurable (1 + |m n|)
      (Eventually.of_forall fun ω ↦ by
        rw [hη_apply, Real.norm_eq_abs]
        have := abs_indicator_abs_le_one_le (ξ n ω)
        calc |τ (ξ n ω) - m n| ≤ |τ (ξ n ω)| + |m n| := abs_sub _ _
          _ ≤ 1 + |m n| := by linarith)
  have hηmean : ∀ n, ∫ ω, η n ω ∂P = 0 := by
    intro n
    have hmn : m n = ∫ ω, τ (ξ n ω) ∂P := by simp only [hm, htrunc n, Function.comp_apply]
    simp only [hη_apply]
    rw [integral_sub (hτξ_int n) (integrable_const _), integral_const, ← hmn]
    simp
  have hηvar : ∀ n, variance (η n) P = variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P := by
    intro n
    rw [htrunc n]
    exact variance_sub_const (hτm.comp (hξ n)).aestronglyMeasurable (m n)
  have hconv := ae_exists_tendsto_sum_of_summable_variance hηm hηind hηL2 hηmean
    (by simpa only [hηvar] using hvar)
  have hBC := ae_eventually_notMem htail
  filter_upwards [hconv, hBC] with ω hω hBCω
  refine exists_tendsto_sum_range_of_eventuallyEq ?_ hω
  filter_upwards [hBCω] with k hk
  have hk' : |ξ k ω| ≤ 1 := by simpa using hk
  rw [hη_apply]
  simp [hτ, Set.indicator_apply, hk', hm]

/-! ### Proposition 5.14 for bounded terms -/

/-- For independent `[0,1]`-valued variables with almost surely finite sum, the expectations
are summable ([kallenberg2021], Proposition 5.14, nontrivial direction, bounded terms). -/
theorem summable_integral_of_ae_tsum_lt_top [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → ℝ} (hζ : ∀ n, Measurable (ζ n)) (hind : iIndepFun ζ P)
    (h0 : ∀ n ω, 0 ≤ ζ n ω) (h1 : ∀ n ω, ζ n ω ≤ 1)
    (hfin : ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ζ n ω)) < ∞) :
    Summable fun n ↦ ∫ ω, ζ n ω ∂P := by
  set Z : Ω → ℝ := fun ω ↦ (∑' n, ENNReal.ofReal (ζ n ω)).toReal with hZ
  have hZm : Measurable Z :=
    (Measurable.tsum fun n ↦ (hζ n).ennreal_ofReal).ennreal_toReal
  have hWint : Integrable (fun ω ↦ Real.exp (-Z ω)) P := by
    refine Integrable.of_bound (hZm.neg.exp).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact ENNReal.toReal_nonneg
  set δ := ∫ ω, Real.exp (-Z ω) ∂P with hδ
  have hδpos : 0 < δ := integral_exp_pos hWint
  have hζint : ∀ n, Integrable (ζ n) P := fun n ↦
    Integrable.of_mem_Icc 0 1 (hζ n).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨h0 n ω, h1 n ω⟩)
  have hexpint : ∀ n, Integrable (fun ω ↦ Real.exp (-1 * ζ n ω)) P := fun n ↦
    Integrable.of_bound ((hζ n).const_mul (-1)).exp.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [h0 n ω])
  have hmgf_le : ∀ n, mgf (ζ n) P (-1) ≤ Real.exp (-(∫ ω, ζ n ω ∂P) / 2) := by
    intro n
    have hle : mgf (ζ n) P (-1) ≤ 1 - (∫ ω, ζ n ω ∂P) / 2 := by
      have : mgf (ζ n) P (-1) ≤ ∫ ω, (1 - ζ n ω / 2) ∂P := by
        refine integral_mono (hexpint n) ((integrable_const 1).sub ((hζint n).div_const 2))
          fun ω ↦ ?_
        simpa [neg_one_mul] using exp_neg_le_one_sub_half (h0 n ω) (h1 n ω)
      rw [integral_sub (integrable_const 1) ((hζint n).div_const 2), integral_div] at this
      simpa using this
    have h2 := Real.add_one_le_exp (-(∫ ω, ζ n ω ∂P) / 2)
    linarith
  have hpartial : ∀ N, δ ≤ Real.exp (-(∑ k ∈ Finset.range N, ∫ ω, ζ k ω ∂P) / 2) := by
    intro N
    calc δ ≤ ∫ ω, Real.exp (-1 * ∑ k ∈ Finset.range N, ζ k ω) ∂P := by
          refine integral_mono_ae hWint ?_ ?_
          · refine Integrable.of_bound
              ((Finset.measurable_sum _ fun k _ ↦ hζ k).const_mul (-1)).exp.aestronglyMeasurable 1
              (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
            have : 0 ≤ ∑ k ∈ Finset.range N, ζ k ω := Finset.sum_nonneg fun k _ ↦ h0 k ω
            linarith
          · filter_upwards [hfin] with ω hω
            rw [Real.exp_le_exp, neg_one_mul, neg_le_neg_iff]
            have hfinsum : ∑ k ∈ Finset.range N, ENNReal.ofReal (ζ k ω) ≤
                ∑' n, ENNReal.ofReal (ζ n ω) := ENNReal.sum_le_tsum _
            have := ENNReal.toReal_mono hω.ne hfinsum
            rwa [ENNReal.toReal_sum (fun k _ ↦ ENNReal.ofReal_ne_top),
              Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_ofReal (h0 k ω)] at this
      _ = mgf (∑ k ∈ Finset.range N, ζ k) P (-1) := by
          simp [mgf, Finset.sum_apply]
      _ = ∏ k ∈ Finset.range N, mgf (ζ k) P (-1) := hind.mgf_sum hζ _
      _ ≤ ∏ k ∈ Finset.range N, Real.exp (-(∫ ω, ζ k ω ∂P) / 2) :=
          Finset.prod_le_prod₀ (fun k _ ↦ mgf_nonneg) fun k _ ↦ hmgf_le k
      _ = Real.exp (-(∑ k ∈ Finset.range N, ∫ ω, ζ k ω ∂P) / 2) := by
          rw [← Real.exp_sum]
          congr 1
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
  refine summable_of_sum_range_le (c := -2 * Real.log δ) (fun n ↦ integral_nonneg (h0 n))
    fun N ↦ ?_
  have := Real.log_le_log hδpos (hpartial N)
  rw [Real.log_exp] at this
  linarith

/-- If the expectations truncated at one are summable, a series of nonnegative terms is
almost surely finite ([kallenberg2021], Proposition 5.14, easy direction). -/
theorem ae_tsum_ofReal_lt_top_of_summable_integral_min [IsProbabilityMeasure P]
    {ζ : ℕ → Ω → ℝ} (hζ : ∀ n, Measurable (ζ n)) (h0 : ∀ n ω, 0 ≤ ζ n ω)
    (hsum : Summable fun n ↦ ∫ ω, min (ζ n ω) 1 ∂P) :
    ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ζ n ω)) < ∞ := by
  have hmin_m : ∀ n, Measurable fun ω ↦ min (ζ n ω) 1 := fun n ↦ (hζ n).min measurable_const
  have hmin_int : ∀ n, Integrable (fun ω ↦ min (ζ n ω) 1) P := fun n ↦
    Integrable.of_mem_Icc 0 1 (hmin_m n).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨le_min (h0 n ω) zero_le_one, min_le_right _ _⟩)
  have hlin : ∫⁻ ω, ∑' n, ENNReal.ofReal (min (ζ n ω) 1) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (hmin_m n).ennreal_ofReal.aemeasurable]
    have : ∀ n, ∫⁻ ω, ENNReal.ofReal (min (ζ n ω) 1) ∂P =
        ENNReal.ofReal (∫ ω, min (ζ n ω) 1 ∂P) := fun n ↦
      (ofReal_integral_eq_lintegral_ofReal (hmin_int n)
        (Eventually.of_forall fun ω ↦ le_min (h0 n ω) zero_le_one)).symm
    simp_rw [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg fun ω ↦ le_min (h0 n ω) zero_le_one) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (Measurable.tsum fun n ↦
    (hmin_m n).ennreal_ofReal).aemeasurable hlin] with ω hω
  have hs : Summable fun n ↦ min (ζ n ω) 1 :=
    (ENNReal.summable_toReal hω.ne).congr fun n ↦
      ENNReal.toReal_ofReal (le_min (h0 n ω) zero_le_one)
  have hev : ∀ᶠ n in atTop, ‖ζ n ω‖ ≤ min (ζ n ω) 1 := by
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hlt : ζ n ω < 1 := by
      rcases min_lt_iff.mp hn with h | h
      · exact h
      · exact absurd h (lt_irrefl _)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 n ω), min_eq_left hlt.le]
  have hsζ : Summable fun n ↦ ζ n ω := hs.of_norm_bounded_eventually_nat hev
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ h0 n ω) hsζ]
  exact ENNReal.ofReal_lt_top

/-! ### Almost sure convergence implies convergence in distribution -/

/-- Almost sure convergence of a sequence of real random variables gives convergence in law to
some probability law, realized by the identity on the real line. -/
theorem exists_tendstoInDistribution_of_ae_exists_tendsto [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n))
    (h : ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ S n ω) atTop (𝓝 s)) :
    ∃ Q : ProbabilityMeasure ℝ,
      TendstoInDistribution S atTop (fun x : ℝ ↦ x) (fun _ ↦ P) (Q : Measure ℝ) := by
  let L : Ω → ℝ := fun ω ↦ limUnder atTop (fun n ↦ S n ω)
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [h] with ω ⟨s, hs⟩
    simp only [L]
    rwa [hs.limUnder_eq]
  have hL : AEMeasurable L P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hS n).aemeasurable) hconv
  have h1 := tendstoInDistribution_of_ae_tendsto (fun n ↦ (hS n).aemeasurable) hL hconv
  let Q : ProbabilityMeasure ℝ := ⟨P.map L, inferInstance⟩
  refine ⟨Q, h1.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert h1.tendsto using 2
  exact congrArg 𝓝 (Subtype.ext Measure.map_id')

/-! ### Book-facing consequences -/

/-- [kallenberg2021], Theorem 5.17 (ii)⇔(iii), for independent variables (symmetry is not
needed). -/
theorem ae_tsum_sq_lt_top_iff_summable_integral_min [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) :
    (∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω ^ 2)) < ∞) ↔
      Summable (fun n ↦ ∫ ω, min (ξ n ω ^ 2) 1 ∂P) := by
  constructor
  · intro h
    refine summable_integral_of_ae_tsum_lt_top (ζ := fun n ω ↦ min (ξ n ω ^ 2) 1)
      (fun n ↦ ((hξ n).pow_const 2).min measurable_const)
      (hind.comp (fun _ x ↦ min (x ^ 2) 1)
        fun _ ↦ (measurable_id.pow_const 2).min measurable_const)
      (fun n ω ↦ le_min (sq_nonneg _) zero_le_one) (fun n ω ↦ min_le_right _ _) ?_
    filter_upwards [h] with ω hω
    exact lt_of_le_of_lt
      (ENNReal.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) hω
  · intro h
    exact ae_tsum_ofReal_lt_top_of_summable_integral_min (ζ := fun n ω ↦ ξ n ω ^ 2)
      (fun n ↦ (hξ n).pow_const 2) (fun n ω ↦ sq_nonneg _) h

/-- [kallenberg2021], Theorem 5.17 (ii)⇒(i): an independent symmetric series with almost surely
finite sum of squares converges almost surely. -/
theorem ae_exists_tendsto_of_ae_tsum_sq_lt_top [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P)
    (h : ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω ^ 2)) < ∞) :
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s) := by
  have hsum := (ae_tsum_sq_lt_top_iff_summable_integral_min hξ hind).mp h
  have htail : (∑' n, P {ω | 1 < |ξ n ω|}) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n, ENNReal.ofReal (∫ ω, min (ξ n ω ^ 2) 1 ∂P)) ?_
      (ENNReal.tsum_le_tsum fun n ↦ measure_one_lt_abs_le_ofReal_integral_min (hξ n))
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one) hsum]
    exact ENNReal.ofReal_ne_top
  have hvar : Summable fun n ↦ variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P :=
    hsum.of_nonneg_of_le (fun n ↦ variance_nonneg _ _)
      fun n ↦ variance_indicator_abs_le_one_le_integral_min (hξ n)
  filter_upwards [ae_exists_tendsto_sum_sub_truncMean hξ hind htail hvar] with ω hω
  simpa [integral_indicator_abs_le_one_eq_zero_of_identDistrib_neg (hsymm _)] using hω

/-- [kallenberg2021], Theorem 5.18, sufficiency of the three series. -/
theorem ae_exists_tendsto_of_three_series [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (h1 : (∑' n, P {ω | 1 < |ξ n ω|}) < ∞)
    (h2 : ∃ s : ℝ, Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), ∫ ω, {ω | |ξ k ω| ≤ 1}.indicator (ξ k) ω ∂P)
      atTop (𝓝 s))
    (h3 : Summable (fun n ↦ variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P)) :
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s) := by
  filter_upwards [ae_exists_tendsto_sum_sub_truncMean hξ hind h1.ne h3] with ω hω
  simpa using exists_tendsto_sum_range_add hω h2

/-! ### Elementary integrals -/

/-- `∫₀ᵃ (1 - t / a) dt = a / 2`. -/
theorem integral_one_sub_div_self {a : ℝ} (ha : 0 < a) :
    ∫ t in (0:ℝ)..a, (1 - t / a) = a / 2 := by
  have ha' : a ≠ 0 := ha.ne'
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) a,
      HasDerivAt (fun t ↦ t - t * t / (2 * a)) (1 - t / a) t := by
    intro t _
    have h := (hasDerivAt_id' t).sub (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const (2 * a))
    convert h using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

/-- The Fejér integral `∫₀ᵃ (1 - t/a) cos (t x) dt = (1 - cos (a x)) / (a x²)` for `x ≠ 0`. -/
theorem integral_fejer_eq {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    ∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * x) = (1 - Real.cos (a * x)) / (a * x ^ 2) := by
  have ha' : a ≠ 0 := ha.ne'
  have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) a, HasDerivAt
      (fun t ↦ (1 - t / a) * Real.sin (t * x) / x - Real.cos (t * x) / (a * x ^ 2))
      ((1 - t / a) * Real.cos (t * x)) t := by
    intro t _
    have h1 : HasDerivAt (fun t ↦ Real.sin (t * x)) (Real.cos (t * x) * x) t :=
      (hasDerivAt_mul_const x).sin
    have h2 : HasDerivAt (fun t ↦ Real.cos (t * x)) (-Real.sin (t * x) * x) t :=
      (hasDerivAt_mul_const x).cos
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 - t / a) (-(1 / a)) t :=
      ((hasDerivAt_id' t).div_const a).const_sub 1
    have h := ((h3.mul h1).div_const x).sub (h2.div_const (a * x ^ 2))
    convert h using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [div_self ha', sub_self, zero_mul, zero_div, sub_zero, mul_zero, Real.sin_zero,
    Real.cos_zero]
  ring

/-- The Fejér integral is nonnegative. -/
theorem integral_fejer_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ ∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero, Real.cos_zero, mul_one]
    rw [integral_one_sub_div_self ha]
    positivity
  · rw [integral_fejer_eq ha hx]
    exact div_nonneg (by linarith [Real.cos_le_one (a * x)]) (by positivity)

/-- The Fejér integral is at most `a / 2`. -/
theorem integral_fejer_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * x) ≤ a / 2 := by
  rw [← integral_one_sub_div_self ha]
  refine intervalIntegral.integral_mono_on ha.le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
  have h1 : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; exact ht.2
  calc (1 - t / a) * Real.cos (t * x) ≤ (1 - t / a) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) h1
    _ = 1 - t / a := mul_one _

/-- The Fejér integral is at least `a / 5` when `|x| ≤ 1 / a`. -/
theorem integral_fejer_ge {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ 1 / a) :
    a / 5 ≤ ∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * x) := by
  have hle : ∀ t ∈ Set.Icc (0:ℝ) a, (1 - t / a) * (2 / 5) ≤ (1 - t / a) * Real.cos (t * x) := by
    intro t ht
    have h1 : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; exact ht.2
    have htx : |t * x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |x| ≤ a * (1 / a) := mul_le_mul ht.2 hx (abs_nonneg _) ha.le
        _ = 1 := by field_simp
    have hcos : 2 / 5 ≤ Real.cos (t * x) := by
      have hb := (abs_le.mp (Real.cos_bound htx)).1
      have hy2 : (t * x) ^ 2 ≤ 1 := by nlinarith [sq_abs (t * x), abs_nonneg (t * x)]
      have hy4 : |t * x| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) htx
      linarith
    exact mul_le_mul_of_nonneg_left hcos h1
  calc a / 5 = (∫ t in (0:ℝ)..a, (1 - t / a)) * (2 / 5) := by
        rw [integral_one_sub_div_self ha]; ring
    _ = ∫ t in (0:ℝ)..a, (1 - t / a) * (2 / 5) := (intervalIntegral.integral_mul_const _ _).symm
    _ ≤ _ := intervalIntegral.integral_mono_on ha.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) hle

/-- Jordan-type bound: `|y| / 2 ≤ |sin y|` for `|y| ≤ 1`. -/
theorem abs_div_two_le_abs_sin {y : ℝ} (hy : |y| ≤ 1) : |y| / 2 ≤ |Real.sin y| := by
  have hpi4 := Real.pi_le_four
  have hpi2 := Real.two_le_pi
  have h1 : 2 / Real.pi * |y| ≤ Real.sin |y| := Real.mul_le_sin (abs_nonneg y) (by linarith)
  have h2 : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  have key : |y| / 2 ≤ Real.sin |y| := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (abs_nonneg y)]
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at key ⊢
    exact key.trans (le_abs_self _)
  · rw [h, Real.sin_neg] at key
    rw [h]
    exact key.trans (neg_le_abs _)

/-- `sin (a - b) ^ 2 ≤ 2 sin a ^ 2 + 2 sin b ^ 2`. -/
theorem sin_sub_sq_le (a b : ℝ) :
    Real.sin (a - b) ^ 2 ≤ 2 * Real.sin a ^ 2 + 2 * Real.sin b ^ 2 := by
  rw [Real.sin_sub]
  have h1 : (Real.sin a * Real.cos b - Real.cos a * Real.sin b) ^ 2 ≤
      2 * (Real.sin a * Real.cos b) ^ 2 + 2 * (Real.cos a * Real.sin b) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin a * Real.cos b + Real.cos a * Real.sin b)]
  have h2 : (Real.sin a * Real.cos b) ^ 2 ≤ Real.sin a ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.cos_sq_le_one b)
  have h3 : (Real.cos a * Real.sin b) ^ 2 ≤ Real.sin b ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (Real.cos_sq_le_one a)
  linarith

/-- Lower bound for the integral of `sin² (t x)` over `[0, η]` by the truncated square of `x`. -/
theorem integral_sin_sq_mul_ge {η : ℝ} (hη : 0 < η) (x : ℝ) :
    min (η ^ 3 / 12) (η / 4) * min (x ^ 2) 1 ≤ ∫ t in (0:ℝ)..η, Real.sin (t * x) ^ 2 := by
  rcases le_or_gt (|x|) (1 / η) with hx | hx
  · have hle : ∀ t ∈ Set.Icc (0:ℝ) η, x ^ 2 / 4 * t ^ 2 ≤ Real.sin (t * x) ^ 2 := by
      intro t ht
      have htx : |t * x| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |x| ≤ η * (1 / η) := mul_le_mul ht.2 hx (abs_nonneg _) hη.le
          _ = 1 := by field_simp
      have hs := abs_div_two_le_abs_sin htx
      calc x ^ 2 / 4 * t ^ 2 = (|t * x| / 2) ^ 2 := by rw [div_pow, sq_abs]; ring
        _ ≤ |Real.sin (t * x)| ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
        _ = Real.sin (t * x) ^ 2 := sq_abs _
    calc min (η ^ 3 / 12) (η / 4) * min (x ^ 2) 1 ≤ η ^ 3 / 12 * x ^ 2 :=
          mul_le_mul (min_le_left _ _) (min_le_left _ _) (by positivity) (by positivity)
      _ = ∫ t in (0:ℝ)..η, x ^ 2 / 4 * t ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          push_cast
          ring
      _ ≤ _ := intervalIntegral.integral_mono_on hη.le
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) hle
  · have hη1 : 0 < 1 / η := one_div_pos.mpr hη
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx
      linarith
    have heq : ∫ t in (0:ℝ)..η, Real.sin (t * x) ^ 2 =
        η / 2 - Real.sin (η * x) * Real.cos (η * x) / (2 * x) := by
      have h := intervalIntegral.integral_comp_mul_right (a := 0) (b := η)
        (fun y ↦ Real.sin y ^ 2) hx0
      simp only [zero_mul] at h
      rw [h, integral_sin_sq]
      simp only [Real.sin_zero, Real.cos_zero, zero_mul, smul_eq_mul, sub_zero, zero_sub]
      field_simp
      ring
    have hsc : |Real.sin (η * x) * Real.cos (η * x)| ≤ 1 / 2 := by
      have := Real.sin_sq_add_cos_sq (η * x)
      rw [abs_mul]
      nlinarith [sq_nonneg (|Real.sin (η * x)| - |Real.cos (η * x)|),
        sq_abs (Real.sin (η * x)), sq_abs (Real.cos (η * x)),
        abs_nonneg (Real.sin (η * x)), abs_nonneg (Real.cos (η * x))]
    have hbound : Real.sin (η * x) * Real.cos (η * x) / (2 * x) ≤ η / 4 := by
      have hxpos : 0 < |x| := abs_pos.mpr hx0
      have h1 : |Real.sin (η * x) * Real.cos (η * x) / (2 * x)| ≤ η / 4 := by
        rw [abs_div, abs_mul (2:ℝ) x, abs_two, div_le_iff₀ (by positivity)]
        have : 1 < |x| * η := by rwa [div_lt_iff₀ hη] at hx
        nlinarith
      exact (le_abs_self _).trans h1
    calc min (η ^ 3 / 12) (η / 4) * min (x ^ 2) 1 ≤ η / 4 * 1 :=
          mul_le_mul (min_le_right _ _) (min_le_right _ _) (by positivity) (by positivity)
      _ ≤ _ := by rw [heq]; linarith

/-! ### Characteristic functions of real variables -/

/-- The second sine moment `t ↦ E sin² (t X)`. -/
noncomputable def sinSqMoment (P : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, Real.sin (t * X ω) ^ 2 ∂P

/-- The characteristic function of a law in terms of its cosine and sine integrals. -/
theorem charFun_map_eq_cos_sin [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    charFun (P.map X) t = ((∫ ω, Real.cos (t * X ω) ∂P : ℝ) : ℂ) +
      ((∫ ω, Real.sin (t * X ω) ∂P : ℝ) : ℂ) * Complex.I := by
  have hc : Integrable (fun ω ↦ Real.cos (t * X ω)) P :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * X ω))
  have hs : Integrable (fun ω ↦ Real.sin (t * X ω)) P :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (t * X ω))
  rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  have h : ∀ ω, Complex.exp (↑t * ↑(X ω) * Complex.I) =
      ((Real.cos (t * X ω) : ℝ) : ℂ) + ((Real.sin (t * X ω) : ℝ) : ℂ) * Complex.I := by
    intro ω
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul]
  simp_rw [h]
  rw [integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

/-- The real part of the characteristic function is the cosine integral. -/
theorem re_charFun_map [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
  rw [charFun_map_eq_cos_sin hX t]
  simp

/-- Integrability of `sin² (t X)`. -/
theorem integrable_sin_sq_mul [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω ↦ Real.sin (t * X ω) ^ 2) P :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)

/-- For a symmetric variable, `‖φ (t)‖ ≤ 1 - E sin² (t X) / 2`. -/
theorem norm_charFun_map_le_of_identDistrib_neg [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hsymm : IdentDistrib X (fun ω ↦ -X ω) P P) (t : ℝ) :
    ‖charFun (P.map X) t‖ ≤ 1 - sinSqMoment P X t / 2 := by
  have hs0 : ∫ ω, Real.sin (t * X ω) ∂P = 0 := by
    have h1 : ∫ ω, Real.sin (t * X ω) ∂P = ∫ ω, Real.sin (t * -X ω) ∂P :=
      (hsymm.comp (show Measurable fun x ↦ Real.sin (t * x) by fun_prop)).integral_eq
    have h2 : ∫ ω, Real.sin (t * -X ω) ∂P = -∫ ω, Real.sin (t * X ω) ∂P := by
      simp only [mul_neg, Real.sin_neg]
      exact integral_neg _
    linarith
  have hnorm : ‖charFun (P.map X) t‖ = |∫ ω, Real.cos (t * X ω) ∂P| := by
    rw [charFun_map_eq_cos_sin hX t, hs0]
    simp
  have hcL2 : MemLp (fun ω ↦ Real.cos (t * X ω)) 2 P :=
    MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * X ω))
  have hvar := variance_nonneg (fun ω ↦ Real.cos (t * X ω)) P
  rw [variance_eq_sub hcL2] at hvar
  have hcos2 : ∫ ω, ((fun ω ↦ Real.cos (t * X ω)) ^ 2) ω ∂P = 1 - sinSqMoment P X t := by
    have : ∀ ω, ((fun ω ↦ Real.cos (t * X ω)) ^ 2) ω = 1 - Real.sin (t * X ω) ^ 2 := by
      intro ω
      simp only [Pi.pow_apply]
      exact Real.cos_sq' _
    simp_rw [this]
    rw [integral_sub (integrable_const 1) (integrable_sin_sq_mul hX t), integral_const]
    simp [sinSqMoment]
  rw [hcos2] at hvar
  have hS0 : 0 ≤ sinSqMoment P X t := integral_nonneg fun ω ↦ sq_nonneg _
  have hS1 : sinSqMoment P X t ≤ 1 := by
    have : sinSqMoment P X t ≤ ∫ _ω, (1 : ℝ) ∂P :=
      integral_mono (integrable_sin_sq_mul hX t) (integrable_const 1)
        fun ω ↦ Real.sin_sq_le_one _
    simpa using this
  rw [hnorm]
  set c := ∫ ω, Real.cos (t * X ω) ∂P
  set S := sinSqMoment P X t
  have hc2 : c ^ 2 ≤ (1 - S / 2) ^ 2 := by nlinarith [sq_nonneg S]
  exact abs_le_of_sq_le_sq hc2 (by linarith)

/-- The concentration inequality: `P (|X| ≤ r) ≤ 5 r ∫₀^{1/r} ‖φ_X‖`. -/
theorem measureReal_abs_le_le_integral_norm_charFun [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {r : ℝ} (hr : 0 < r) :
    P.real {ω | |X ω| ≤ r} ≤ 5 * r * ∫ t in (0:ℝ)..r⁻¹, ‖charFun (P.map X) t‖ := by
  set a := r⁻¹ with ha_def
  have ha : 0 < a := inv_pos.mpr hr
  have hra : r = 1 / a := by rw [ha_def, one_div, inv_inv]
  have hKcont : Continuous fun x : ℝ ↦ ∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * x) := by
    fun_prop
  have hint_K : Integrable (fun ω ↦ ∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * X ω)) P :=
    Integrable.of_bound (hKcont.measurable.comp hX).aestronglyMeasurable a
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_fejer_nonneg ha _)]
        linarith [integral_fejer_le ha (X ω)])
  have hS : MeasurableSet {ω | |X ω| ≤ r} :=
    measurableSet_le (continuous_abs.measurable.comp hX) measurable_const
  have step1 : a / 5 * P.real {ω | |X ω| ≤ r} ≤
      ∫ ω, (∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * X ω)) ∂P := by
    rw [← integral_indicator_one hS, ← integral_const_mul]
    refine integral_mono (((integrable_const (1 : ℝ)).indicator hS).const_mul _) hint_K
      fun ω ↦ ?_
    by_cases hω : ω ∈ {ω | |X ω| ≤ r}
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      exact integral_fejer_ge ha (hra ▸ hω)
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact integral_fejer_nonneg ha _
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
      (1 - t / a) * Real.cos (t * X ω)) := by
    change Measurable fun p : ℝ × Ω ↦ (1 - p.1 / a) * Real.cos (p.1 * X p.2)
    fun_prop
  have h_int : Integrable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
      (1 - t / a) * Real.cos (t * X ω)) ((volume.restrict (Set.uIoc 0 a)).prod P) := by
    rw [Set.uIoc_of_le ha.le]
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp ↦ ?_
    obtain ⟨⟨hp1, hp2⟩, -⟩ := hp
    have h1 : 0 ≤ 1 - p.1 / a := by rw [sub_nonneg, div_le_one ha]; exact hp2
    have h2 : 1 - p.1 / a ≤ 1 := by
      have : 0 ≤ p.1 / a := div_nonneg hp1.le ha.le
      linarith
    show ‖(1 - p.1 / a) * Real.cos (p.1 * X p.2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    calc (1 - p.1 / a) * |Real.cos (p.1 * X p.2)| ≤ 1 * 1 :=
          mul_le_mul h2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hswap := intervalIntegral_integral_swap h_int
  have step2 : ∫ ω, (∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * X ω)) ∂P =
      ∫ t in (0:ℝ)..a, (1 - t / a) * (charFun (P.map X) t).re := by
    calc ∫ ω, (∫ t in (0:ℝ)..a, (1 - t / a) * Real.cos (t * X ω)) ∂P
        = ∫ t in (0:ℝ)..a, ∫ ω, (1 - t / a) * Real.cos (t * X ω) ∂P := hswap.symm
      _ = ∫ t in (0:ℝ)..a, (1 - t / a) * (charFun (P.map X) t).re := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [integral_const_mul, re_charFun_map hX]
  have step3 : ∫ t in (0:ℝ)..a, (1 - t / a) * (charFun (P.map X) t).re ≤
      ∫ t in (0:ℝ)..a, ‖charFun (P.map X) t‖ := by
    refine intervalIntegral.integral_mono_on ha.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
    have h1 : 0 ≤ 1 - t / a := by rw [sub_nonneg, div_le_one ha]; exact ht.2
    have h2 : 1 - t / a ≤ 1 := by
      have : 0 ≤ t / a := div_nonneg ht.1 ha.le
      linarith
    calc (1 - t / a) * (charFun (P.map X) t).re ≤ (1 - t / a) * ‖charFun (P.map X) t‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1
      _ ≤ 1 * ‖charFun (P.map X) t‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖charFun (P.map X) t‖ := one_mul _
  have hfinal := step1.trans (step2 ▸ step3)
  calc P.real {ω | |X ω| ≤ r} = 5 * r * (a / 5 * P.real {ω | |X ω| ≤ r}) := by
        rw [ha_def]; field_simp
    _ ≤ 5 * r * ∫ t in (0:ℝ)..a, ‖charFun (P.map X) t‖ :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)

/-! ### A Steinhaus argument -/

/-- If nonnegative continuous functions `s n` on `ℝ` satisfy `s n (u - v) ≤ 2 s n u + 2 s n v`
and the sums of their integrals over every interval `[0, η]` diverge, then `∑ s n t = ∞` for
almost every `t`. -/
theorem ae_tsum_ofReal_eq_top_of_sub_le {s : ℕ → ℝ → ℝ} (hs_cont : ∀ n, Continuous (s n))
    (hs0 : ∀ n t, 0 ≤ s n t)
    (hsub : ∀ n u v, s n (u - v) ≤ 2 * s n u + 2 * s n v)
    (hdiv : ∀ η : ℝ, 0 < η → ∑' n, ENNReal.ofReal (∫ t in (0:ℝ)..η, s n t) = ∞) :
    ∀ᵐ t ∂volume, ∑' n, ENNReal.ofReal (s n t) = ∞ := by
  have hGm : Measurable fun t ↦ ∑' n, ENNReal.ofReal (s n t) :=
    Measurable.tsum fun n ↦ (hs_cont n).measurable.ennreal_ofReal
  have hGsub : ∀ u v, ∑' n, ENNReal.ofReal (s n (u - v)) ≤
      2 * ∑' n, ENNReal.ofReal (s n u) + 2 * ∑' n, ENNReal.ofReal (s n v) := by
    intro u v
    calc ∑' n, ENNReal.ofReal (s n (u - v))
        ≤ ∑' n, (2 * ENNReal.ofReal (s n u) + 2 * ENNReal.ofReal (s n v)) := by
          refine ENNReal.tsum_le_tsum fun n ↦ ?_
          calc ENNReal.ofReal (s n (u - v)) ≤ ENNReal.ofReal (2 * s n u + 2 * s n v) :=
                ENNReal.ofReal_le_ofReal (hsub n u v)
            _ = 2 * ENNReal.ofReal (s n u) + 2 * ENNReal.ofReal (s n v) := by
                rw [ENNReal.ofReal_add (by linarith [hs0 n u]) (by linarith [hs0 n v]),
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
                simp
      _ = 2 * ∑' n, ENNReal.ofReal (s n u) + 2 * ∑' n, ENNReal.ofReal (s n v) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  rw [ae_iff]
  have hcover : {t | ¬ (∑' n, ENNReal.ofReal (s n t) = ∞)} ⊆
      ⋃ M : ℕ, {t | ∑' n, ENNReal.ofReal (s n t) ≤ M} := by
    intro t ht
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt ht
    exact Set.mem_iUnion.mpr ⟨M, hM.le⟩
  refine measure_mono_null hcover (measure_iUnion_null fun M ↦ ?_)
  by_contra hpos
  have hpos' : 0 < volume {t | ∑' n, ENNReal.ofReal (s n t) ≤ M} := pos_iff_ne_zero.mpr hpos
  have hmeasM : MeasurableSet {t | ∑' n, ENNReal.ofReal (s n t) ≤ M} :=
    measurableSet_le hGm measurable_const
  have hnhds := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _ hmeasM hpos'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hη : 0 < ε / 2 := half_pos hε
  have hbound : ∀ t ∈ Set.Ioc 0 (ε / 2), ∑' n, ENNReal.ofReal (s n t) ≤ 4 * M := by
    intro t ht
    have htb : t ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
      linarith [ht.2]
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_sub.mp (hball htb)
    have hu' : ∑' n, ENNReal.ofReal (s n u) ≤ M := hu
    have hv' : ∑' n, ENNReal.ofReal (s n v) ≤ M := hv
    calc ∑' n, ENNReal.ofReal (s n (u - v))
        ≤ 2 * ∑' n, ENNReal.ofReal (s n u) + 2 * ∑' n, ENNReal.ofReal (s n v) := hGsub u v
      _ ≤ 2 * M + 2 * M := by gcongr
      _ = 4 * M := by ring
  have hlint : ∫⁻ t in Set.Ioc 0 (ε / 2), ∑' n, ENNReal.ofReal (s n t) ≤
      4 * M * volume (Set.Ioc (0:ℝ) (ε / 2)) := by
    calc ∫⁻ t in Set.Ioc 0 (ε / 2), ∑' n, ENNReal.ofReal (s n t)
        ≤ ∫⁻ _t in Set.Ioc 0 (ε / 2), (4 * M : ℝ≥0∞) :=
          setLIntegral_mono measurable_const fun t ht ↦ hbound t ht
      _ = 4 * M * volume (Set.Ioc (0:ℝ) (ε / 2)) := setLIntegral_const _ _
  have hfin : ∫⁻ t in Set.Ioc 0 (ε / 2), ∑' n, ENNReal.ofReal (s n t) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hlint
    rw [Real.volume_Ioc]
    finiteness
  apply hfin
  rw [lintegral_tsum fun n ↦ (hs_cont n).measurable.ennreal_ofReal.aemeasurable]
  have hterm : ∀ n, ∫⁻ t in Set.Ioc 0 (ε / 2), ENNReal.ofReal (s n t) =
      ENNReal.ofReal (∫ t in (0:ℝ)..(ε / 2), s n t) := by
    intro n
    rw [intervalIntegral.integral_of_le hη.le, ofReal_integral_eq_lintegral_ofReal
      ((hs_cont n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun t ↦ hs0 n t)]
  simp_rw [hterm]
  exact hdiv _ hη

/-! ### Theorem 5.17: divergence of symmetric series -/

/-- [kallenberg2021], Theorem 5.17, divergence supplement: for independent symmetric variables
whose squares do not have an almost surely finite sum, `|S_n| → ∞` in probability. -/
theorem tendsto_measure_lt_abs_sum_of_not_ae_tsum_sq_lt_top [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P)
    (hfail : ¬ (∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω ^ 2)) < ∞)) :
    ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ P {ω | r < |∑ k ∈ Finset.range (n + 1), ξ k ω|}) atTop (𝓝 1) := by
  have hnot : ¬ Summable (fun n ↦ ∫ ω, min (ξ n ω ^ 2) 1 ∂P) := fun h ↦
    hfail ((ae_tsum_sq_lt_top_iff_summable_integral_min hξ hind).mpr h)
  have hs0 : ∀ n t, 0 ≤ sinSqMoment P (ξ n) t := fun n t ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hs_cont : ∀ n, Continuous (sinSqMoment P (ξ n)) := by
    intro n
    have hξn := hξ n
    exact continuous_of_dominated (F := fun t ω ↦ Real.sin (t * ξ n ω) ^ 2) (bound := fun _ ↦ 1)
      (fun t ↦ by fun_prop)
      (fun t ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)
      (integrable_const 1) (Eventually.of_forall fun ω ↦ by fun_prop)
  have hsub : ∀ n u v, sinSqMoment P (ξ n) (u - v) ≤
      2 * sinSqMoment P (ξ n) u + 2 * sinSqMoment P (ξ n) v := by
    intro n u v
    simp only [sinSqMoment]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_sin_sq_mul (hξ n) u).const_mul 2)
        ((integrable_sin_sq_mul (hξ n) v).const_mul 2)]
    refine integral_mono (integrable_sin_sq_mul (hξ n) _)
      (((integrable_sin_sq_mul (hξ n) u).const_mul 2).add
        ((integrable_sin_sq_mul (hξ n) v).const_mul 2)) fun ω ↦ ?_
    simp only [sub_mul]
    exact sin_sub_sq_le _ _
  have hdiv : ∀ η : ℝ, 0 < η →
      ∑' n, ENNReal.ofReal (∫ t in (0:ℝ)..η, sinSqMoment P (ξ n) t) = ∞ := by
    intro η hη
    set c := min (η ^ 3 / 12) (η / 4) with hc_def
    have hc : 0 < c := lt_min (by positivity) (by positivity)
    have hle : ∀ n, ENNReal.ofReal (c * ∫ ω, min (ξ n ω ^ 2) 1 ∂P) ≤
        ENNReal.ofReal (∫ t in (0:ℝ)..η, sinSqMoment P (ξ n) t) := by
      intro n
      refine ENNReal.ofReal_le_ofReal ?_
      have hξn := hξ n
      have hmeas : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
          Real.sin (t * ξ n ω) ^ 2) := by
        change Measurable fun p : ℝ × Ω ↦ Real.sin (p.1 * ξ n p.2) ^ 2
        fun_prop
      have h_int : Integrable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦
          Real.sin (t * ξ n ω) ^ 2) ((volume.restrict (Set.uIoc 0 η)).prod P) := by
        rw [Set.uIoc_of_le hη.le]
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ ?_)
        show ‖Real.sin (p.1 * ξ n p.2) ^ 2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact Real.sin_sq_le_one _
      have hswap := intervalIntegral_integral_swap h_int
      have hmin_int : Integrable (fun ω ↦ min (ξ n ω ^ 2) 1) P :=
        Integrable.of_mem_Icc 0 1 ((hξn.pow_const 2).min measurable_const).aemeasurable
          (Eventually.of_forall fun ω ↦ ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩)
      calc c * ∫ ω, min (ξ n ω ^ 2) 1 ∂P = ∫ ω, c * min (ξ n ω ^ 2) 1 ∂P :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ ω, (∫ t in (0:ℝ)..η, Real.sin (t * ξ n ω) ^ 2) ∂P := by
            have hKc : Continuous fun x : ℝ ↦ ∫ t in (0:ℝ)..η, Real.sin (t * x) ^ 2 := by
              fun_prop
            refine integral_mono (hmin_int.const_mul _) ?_ fun ω ↦ integral_sin_sq_mul_ge hη _
            refine Integrable.of_bound (hKc.measurable.comp hξn).aestronglyMeasurable η
              (Eventually.of_forall fun ω ↦ ?_)
            have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η) (C := 1)
              (f := fun t ↦ Real.sin (t * ξ n ω) ^ 2) (fun t _ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                exact Real.sin_sq_le_one _)
            rwa [sub_zero, abs_of_pos hη, one_mul] at this
        _ = ∫ t in (0:ℝ)..η, sinSqMoment P (ξ n) t := hswap.symm
    refine eq_top_mono (ENNReal.tsum_le_tsum hle) ?_
    by_contra hne
    apply hnot
    have hsum := ENNReal.summable_toReal hne
    have hsum' : Summable fun n ↦ c * ∫ ω, min (ξ n ω ^ 2) 1 ∂P :=
      hsum.congr fun n ↦ ENNReal.toReal_ofReal
        (mul_nonneg hc.le (integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one))
    exact (summable_mul_left_iff hc.ne').mp hsum'
  have hG := ae_tsum_ofReal_eq_top_of_sub_le hs_cont hs0 hsub hdiv
  have hφ : ∀ n t, ‖charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)) t‖ ≤
      Real.exp (-(∑ k ∈ Finset.range (n + 1), sinSqMoment P (ξ k) t) / 2) := by
    intro n t
    rw [(iIndepFun_iff_finset.mp hind (Finset.range (n + 1))).charFun_map_fun_finsetSum_eq_prod
      (fun k _ ↦ (hξ k).aemeasurable), Finset.prod_apply, norm_prod]
    calc ∏ k ∈ Finset.range (n + 1), ‖charFun (P.map (ξ k)) t‖
        ≤ ∏ k ∈ Finset.range (n + 1), Real.exp (-(sinSqMoment P (ξ k) t) / 2) :=
          Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦
            (norm_charFun_map_le_of_identDistrib_neg (hξ k) (hsymm k) t).trans (by
              have := Real.add_one_le_exp (-(sinSqMoment P (ξ k) t) / 2)
              linarith)
      _ = Real.exp (-(∑ k ∈ Finset.range (n + 1), sinSqMoment P (ξ k) t) / 2) := by
          rw [← Real.exp_sum]
          congr 1
          rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hφlim : ∀ᵐ t ∂volume, Tendsto (fun n ↦
      ‖charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)) t‖) atTop (𝓝 0) := by
    filter_upwards [hG] with t ht
    have hns : ¬ Summable (fun k ↦ sinSqMoment P (ξ k) t) := fun h ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hs0 k t) h] at ht
      exact ENNReal.ofReal_ne_top ht
    have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ hs0 k t)).mp hns
    have htend' : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), sinSqMoment P (ξ k) t)
        atTop atTop := htend.comp (tendsto_add_atTop_nat 1)
    have hexp : Tendsto (fun n ↦ Real.exp
        (-(∑ k ∈ Finset.range (n + 1), sinSqMoment P (ξ k) t) / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp htend').atBot_div_const two_pos)
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ hφ n t) hexp
  intro r hr
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hint_lim : Tendsto (fun n ↦ ∫ t in (0:ℝ)..r⁻¹,
      ‖charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)) t‖) atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le hr']
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 r⁻¹))
      (F := fun n t ↦ ‖charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)) t‖)
      (f := fun _ ↦ (0:ℝ)) (fun _ ↦ 1) (fun n ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun t ↦ by
        rw [norm_norm]; exact norm_charFun_le_one t) (ae_restrict_of_ae hφlim)
    simpa using h
  have hsmall : Tendsto (fun n ↦ P.real {ω | |∑ k ∈ Finset.range (n + 1), ξ k ω| ≤ r})
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦
      measureReal_abs_le_le_integral_norm_charFun
        (Finset.measurable_sum _ fun k _ ↦ hξ k) hr) ?_
    simpa using hint_lim.const_mul (5 * r)
  have heq : ∀ n, P {ω | r < |∑ k ∈ Finset.range (n + 1), ξ k ω|} =
      ENNReal.ofReal (1 - P.real {ω | |∑ k ∈ Finset.range (n + 1), ξ k ω| ≤ r}) := by
    intro n
    have hmeas : MeasurableSet {ω | |∑ k ∈ Finset.range (n + 1), ξ k ω| ≤ r} :=
      measurableSet_le (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun k _ ↦ hξ k)) measurable_const
    have hcompl : {ω | r < |∑ k ∈ Finset.range (n + 1), ξ k ω|} =
        {ω | |∑ k ∈ Finset.range (n + 1), ξ k ω| ≤ r}ᶜ := by
      ext ω
      simp [not_le]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hcompl]
    congr 1
    exact probReal_compl_eq_one_sub hmeas
  have h1 : Tendsto (fun n ↦ 1 - P.real {ω | |∑ k ∈ Finset.range (n + 1), ξ k ω| ≤ r})
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hsmall
  have h2 := ENNReal.tendsto_ofReal h1
  rw [ENNReal.ofReal_one] at h2
  exact h2.congr fun n ↦ (heq n).symm

/-- [kallenberg2021], Theorem 5.17 (i)⇒(ii): an almost surely convergent independent symmetric
series has an almost surely finite sum of squares. -/
theorem ae_tsum_sq_lt_top_of_ae_exists_tendsto [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P)
    (h : ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s)) :
    ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω ^ 2)) < ∞ := by
  by_contra hfail
  have hdiv := tendsto_measure_lt_abs_sum_of_not_ae_tsum_sq_lt_top hξ hind hsymm hfail
  have hSm : ∀ n, Measurable fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω :=
    fun n ↦ Finset.measurable_sum _ fun k _ ↦ hξ k
  let B : ℕ → Set Ω := fun R ↦ {ω | ∀ n, |∑ k ∈ Finset.range (n + 1), ξ k ω| ≤ R}
  have hBmeas : ∀ R, MeasurableSet (B R) := fun R ↦ by
    simp only [B, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_le (continuous_abs.measurable.comp (hSm n)) measurable_const
  have hBmono : Monotone B := fun R R' hRR' ω hω n ↦
    (hω n).trans (Nat.cast_le.mpr hRR')
  have hBunion : P (⋃ R, B R) = 1 := by
    rw [← mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hBmeas)]
    filter_upwards [h] with ω ⟨s, hs⟩
    obtain ⟨M, hM⟩ := hs.abs.bddAbove_range
    obtain ⟨R, hR⟩ := exists_nat_ge M
    exact Set.mem_iUnion.mpr ⟨R, fun n ↦ (hM ⟨n, rfl⟩).trans hR⟩
  have htend := tendsto_measure_iUnion_atTop (μ := P) hBmono
  rw [hBunion] at htend
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  obtain ⟨R, hR, hR1⟩ := ((htend.eventually (lt_mem_nhds hhalf)).and
    (eventually_ge_atTop 1)).exists
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  obtain ⟨n, hn⟩ := ((hdiv R hRpos).eventually (lt_mem_nhds hhalf)).exists
  have hdisj : Disjoint {ω | (R : ℝ) < |∑ k ∈ Finset.range (n + 1), ξ k ω|} (B R) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact absurd (h2 n) (not_le.mpr h1)
  have hsum := measure_union hdisj (hBmeas R) (μ := P)
  have hle : P ({ω | (R : ℝ) < |∑ k ∈ Finset.range (n + 1), ξ k ω|} ∪ B R) ≤ 1 := prob_le_one
  rw [hsum] at hle
  have : (1 : ℝ≥0∞) < P {ω | (R : ℝ) < |∑ k ∈ Finset.range (n + 1), ξ k ω|} + P (B R) := by
    calc (1 : ℝ≥0∞) = 1 / 2 + 1 / 2 := (ENNReal.add_halves 1).symm
      _ < _ := ENNReal.add_lt_add hn hR
  exact absurd hle (not_le.mpr this)

/-! ### Theorem 5.18: symmetrization through characteristic functions -/

/-- Product of two numbers of absolute value at most one. -/
theorem abs_mul_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 := by
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- The second sine moment is continuous. -/
theorem continuous_sinSqMoment [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    Continuous (sinSqMoment P X) := by
  unfold sinSqMoment
  exact continuous_of_dominated
    (fun t ↦ (Measurable.aestronglyMeasurable (by fun_prop)))
    (fun t ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one _)
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ by fun_prop)

/-- Integrated sine moments control the truncated second moment. -/
theorem mul_integral_min_sq_le_integral_sinSqMoment [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {η : ℝ} (hη : 0 < η) :
    min (η ^ 3 / 12) (η / 4) * ∫ ω, min (X ω ^ 2) 1 ∂P ≤
      ∫ t in (0:ℝ)..η, sinSqMoment P X t := by
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦ Real.sin (t * X ω) ^ 2) := by
    change Measurable fun p : ℝ × Ω ↦ Real.sin (p.1 * X p.2) ^ 2
    fun_prop
  have h_int : Integrable (Function.uncurry fun (t : ℝ) (ω : Ω) ↦ Real.sin (t * X ω) ^ 2)
      ((volume.restrict (Set.uIoc 0 η)).prod P) := by
    rw [Set.uIoc_of_le hη.le]
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    show ‖Real.sin (p.1 * X p.2) ^ 2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  have hswap := intervalIntegral_integral_swap h_int
  have hmin_int : Integrable (fun ω ↦ min (X ω ^ 2) 1) P :=
    Integrable.of_mem_Icc 0 1 ((hX.pow_const 2).min measurable_const).aemeasurable
      (Eventually.of_forall fun ω ↦ ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩)
  have hKc : Continuous fun x : ℝ ↦ ∫ t in (0:ℝ)..η, Real.sin (t * x) ^ 2 := by fun_prop
  calc min (η ^ 3 / 12) (η / 4) * ∫ ω, min (X ω ^ 2) 1 ∂P
      = ∫ ω, min (η ^ 3 / 12) (η / 4) * min (X ω ^ 2) 1 ∂P := (integral_const_mul _ _).symm
    _ ≤ ∫ ω, (∫ t in (0:ℝ)..η, Real.sin (t * X ω) ^ 2) ∂P := by
        refine integral_mono (hmin_int.const_mul _) ?_ fun ω ↦ integral_sin_sq_mul_ge hη _
        refine Integrable.of_bound (hKc.measurable.comp hX).aestronglyMeasurable η
          (Eventually.of_forall fun ω ↦ ?_)
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η) (C := 1)
          (f := fun t ↦ Real.sin (t * X ω) ^ 2) (fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact Real.sin_sq_le_one _)
        rwa [sub_zero, abs_of_pos hη, one_mul] at this
    _ = ∫ t in (0:ℝ)..η, sinSqMoment P X t := hswap.symm

/-- `‖φ_X (t)‖² = 1 - 2 E sin² (t (X - X') / 2)`, the symmetrization being realized on
`P ⊗ P`. -/
theorem sq_norm_charFun_map_eq_one_sub [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (t : ℝ) :
    ‖charFun (P.map X) t‖ ^ 2 =
      1 - 2 * sinSqMoment (P.prod P) (fun p ↦ (X p.1 - X p.2) / 2) t := by
  have hre : (charFun (P.map X) t).re = ∫ ω, Real.cos (t * X ω) ∂P := by
    rw [charFun_map_eq_cos_sin hX t]; simp
  have him : (charFun (P.map X) t).im = ∫ ω, Real.sin (t * X ω) ∂P := by
    rw [charFun_map_eq_cos_sin hX t]; simp
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hpt : ∀ p : Ω × Ω, Real.sin (t * ((X p.1 - X p.2) / 2)) ^ 2 =
      1 / 2 - (Real.cos (t * X p.1) * Real.cos (t * X p.2) +
        Real.sin (t * X p.1) * Real.sin (t * X p.2)) / 2 := by
    intro p
    have h1 := Real.cos_two_mul (t * ((X p.1 - X p.2) / 2))
    have h2 := Real.cos_sq' (t * ((X p.1 - X p.2) / 2))
    rw [show 2 * (t * ((X p.1 - X p.2) / 2)) = t * X p.1 - t * X p.2 by ring,
      Real.cos_sub] at h1
    linarith
  have hcc : Integrable (fun p : Ω × Ω ↦ Real.cos (t * X p.1) * Real.cos (t * X p.2))
      (P.prod P) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact abs_mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  have hss : Integrable (fun p : Ω × Ω ↦ Real.sin (t * X p.1) * Real.sin (t * X p.2))
      (P.prod P) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact abs_mul_abs_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
  have hsum2 : Integrable (fun p : Ω × Ω ↦ (Real.cos (t * X p.1) * Real.cos (t * X p.2) +
      Real.sin (t * X p.1) * Real.sin (t * X p.2)) / 2) (P.prod P) :=
    (hcc.add hss).div_const 2
  have icc : ∫ p, Real.cos (t * X p.1) * Real.cos (t * X p.2) ∂(P.prod P) =
      (∫ ω, Real.cos (t * X ω) ∂P) * ∫ ω, Real.cos (t * X ω) ∂P :=
    integral_prod_mul (fun ω ↦ Real.cos (t * X ω)) (fun ω ↦ Real.cos (t * X ω))
  have iss : ∫ p, Real.sin (t * X p.1) * Real.sin (t * X p.2) ∂(P.prod P) =
      (∫ ω, Real.sin (t * X ω) ∂P) * ∫ ω, Real.sin (t * X ω) ∂P :=
    integral_prod_mul (fun ω ↦ Real.sin (t * X ω)) (fun ω ↦ Real.sin (t * X ω))
  simp only [sinSqMoment]
  simp_rw [hpt]
  rw [integral_sub (integrable_const _) hsum2, integral_const, integral_div,
    integral_add hcc hss, icc, iss]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- If the partial products of the characteristic-function norms stay above `1 / 2` on
`[0, δ]`, the symmetrized truncated second moments are summable. -/
theorem summable_integral_min_sq_half_sub_of_le_prod [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) {δ : ℝ} (hδ : 0 < δ)
    (hprod : ∀ t ∈ Set.Icc (0:ℝ) δ, ∀ n,
      (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range (n + 1), ‖charFun (P.map (ξ k)) t‖) :
    Summable fun k ↦ ∫ p, min (((ξ k p.1 - ξ k p.2) / 2) ^ 2) 1 ∂(P.prod P) := by
  have hYm : ∀ k, Measurable fun p : Ω × Ω ↦ (ξ k p.1 - ξ k p.2) / 2 := fun k ↦ by
    have := hξ k
    fun_prop
  have hpartial : ∀ t ∈ Set.Icc (0:ℝ) δ, ∀ n, ∑ k ∈ Finset.range (n + 1),
      sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2) t ≤ Real.log 2 := by
    intro t ht n
    have h1 := hprod t ht n
    have hsq : ∀ k, ‖charFun (P.map (ξ k)) t‖ ^ 2 ≤
        Real.exp (-(2 * sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2) t)) := by
      intro k
      rw [sq_norm_charFun_map_eq_one_sub (hξ k) t]
      have := Real.add_one_le_exp
        (-(2 * sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2) t))
      linarith
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ Real.exp (-(2 * ∑ k ∈ Finset.range (n + 1),
        sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2) t)) := by
      calc (1 / 2 : ℝ) ^ 2 ≤ (∏ k ∈ Finset.range (n + 1), ‖charFun (P.map (ξ k)) t‖) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) h1 2
        _ = ∏ k ∈ Finset.range (n + 1), ‖charFun (P.map (ξ k)) t‖ ^ 2 :=
            (Finset.prod_pow _ _ _).symm
        _ ≤ ∏ k ∈ Finset.range (n + 1), Real.exp
              (-(2 * sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2) t)) :=
            Finset.prod_le_prod₀ (fun k _ ↦ sq_nonneg _) fun k _ ↦ hsq k
        _ = _ := by rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    have h3 := Real.log_le_log (by norm_num) h2
    rw [Real.log_exp] at h3
    have h4 : Real.log ((1 / 2 : ℝ) ^ 2) = -(2 * Real.log 2) := by
      rw [Real.log_pow, one_div, Real.log_inv]
      push_cast
      ring
    linarith
  set c := min (δ ^ 3 / 12) (δ / 4) with hc_def
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcont : ∀ k, Continuous (sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2)) :=
    fun k ↦ continuous_sinSqMoment (hYm k)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine summable_of_sum_range_le (c := Real.log 2 * δ / c)
    (fun k ↦ integral_nonneg fun p ↦ le_min (sq_nonneg _) zero_le_one) fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hint_sum : ∫ t in (0:ℝ)..δ, ∑ k ∈ Finset.range (n + 1),
      sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2) t ≤ Real.log 2 * δ := by
    calc _ ≤ ∫ _t in (0:ℝ)..δ, Real.log 2 :=
          intervalIntegral.integral_mono_on hδ.le
            (Continuous.intervalIntegrable (continuous_finsetSum _ fun k _ ↦ hcont k) _ _)
            intervalIntegrable_const fun t ht ↦ hpartial t ht n
      _ = Real.log 2 * δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hcont k).intervalIntegrable _ _] at hint_sum
  have hlow : ∀ k, c * ∫ p, min (((ξ k p.1 - ξ k p.2) / 2) ^ 2) 1 ∂(P.prod P) ≤
      ∫ t in (0:ℝ)..δ, sinSqMoment (P.prod P) (fun p ↦ (ξ k p.1 - ξ k p.2) / 2) t :=
    fun k ↦ mul_integral_min_sq_le_integral_sinSqMoment (hYm k) hδ
  have hfin : c * ∑ k ∈ Finset.range (n + 1),
      ∫ p, min (((ξ k p.1 - ξ k p.2) / 2) ^ 2) 1 ∂(P.prod P) ≤ Real.log 2 * δ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hlow k).trans hint_sum
  rw [le_div_iff₀ hc]
  linarith

/-- If the characteristic functions of the partial sums of an independent sequence converge to
a function continuous at `0` with value `1`, the partial products of the norms of the
individual characteristic functions stay above `1 / 2` near `0`. -/
theorem exists_pos_forall_half_le_prod_norm_charFun [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) {f : ℝ → ℂ}
    (hf : ContinuousAt f 0) (hf0 : f 0 = 1)
    (hlim : ∀ t, Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)) t)
      atTop (𝓝 (f t))) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0:ℝ) δ, ∀ n,
      (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range (n + 1), ‖charFun (P.map (ξ k)) t‖ := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousAt_iff.mp hf (1 / 2) (by norm_num)
  refine ⟨δ₀ / 2, half_pos hδ₀, fun t ht n ↦ ?_⟩
  have htδ : dist t 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hft : 1 / 2 < ‖f t‖ := by
    have h1 := hball htδ
    rw [hf0, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (1 : ℂ) (f t)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  have hanti : Antitone fun n ↦ ∏ k ∈ Finset.range (n + 1), ‖charFun (P.map (ξ k)) t‖ := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [Finset.prod_range_succ _ (n + 1)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun k _ ↦ norm_nonneg _)
      (norm_charFun_le_one t)
  have hlim_a : Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), ‖charFun (P.map (ξ k)) t‖)
      atTop (𝓝 ‖f t‖) := by
    refine (hlim t).norm.congr fun n ↦ ?_
    rw [(iIndepFun_iff_finset.mp hind (Finset.range (n + 1))).charFun_map_fun_finsetSum_eq_prod
      (fun k _ ↦ (hξ k).aemeasurable), Finset.prod_apply, norm_prod]
  exact hft.le.trans (hanti.le_of_tendsto hlim_a n)

/-- For a variable bounded by one, the variance is twice the symmetrized truncated moment. -/
theorem variance_eq_two_mul_integral_min_sq_half_sub [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (hb : ∀ ω, |X ω| ≤ 1) :
    variance X P = 2 * ∫ p, min (((X p.1 - X p.2) / 2) ^ 2) 1 ∂(P.prod P) := by
  have hmin : ∀ p : Ω × Ω, min (((X p.1 - X p.2) / 2) ^ 2) 1 = ((X p.1 - X p.2) / 2) ^ 2 := by
    intro p
    apply min_eq_left
    have h1 := hb p.1
    have h2 := hb p.2
    have : |(X p.1 - X p.2) / 2| ≤ 1 := by
      rw [abs_div, abs_two, div_le_one two_pos]
      exact (abs_sub _ _).trans (by linarith)
    nlinarith [sq_abs ((X p.1 - X p.2) / 2), abs_nonneg ((X p.1 - X p.2) / 2)]
  simp_rw [hmin]
  have hL2 : MemLp X 2 P := MemLp.of_bound hX.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)
  have hexp : ∀ p : Ω × Ω, ((X p.1 - X p.2) / 2) ^ 2 =
      (X p.1 ^ 2 * 1) / 4 + (1 * X p.2 ^ 2) / 4 - (X p.1 * X p.2) / 2 := fun p ↦ by ring
  simp_rw [hexp]
  have hb2 : ∀ ω, |X ω ^ 2| ≤ 1 := fun ω ↦ by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb ω)
  have hX1 : Measurable fun p : Ω × Ω ↦ X p.1 := hX.comp measurable_fst
  have hX2 : Measurable fun p : Ω × Ω ↦ X p.2 := hX.comp measurable_snd
  have j1 : Integrable (fun p : Ω × Ω ↦ X p.1 ^ 2 * 1) (P.prod P) :=
    Integrable.of_bound ((hX1.pow_const 2).mul_const 1).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs, mul_one]; exact hb2 _)
  have j2 : Integrable (fun p : Ω × Ω ↦ 1 * X p.2 ^ 2) (P.prod P) :=
    Integrable.of_bound ((hX2.pow_const 2).const_mul 1).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs, one_mul]; exact hb2 _)
  have j3 : Integrable (fun p : Ω × Ω ↦ X p.1 * X p.2) (P.prod P) :=
    Integrable.of_bound (hX1.mul hX2).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact abs_mul_abs_le_one (hb _) (hb _))
  have i1 : ∫ p, X p.1 ^ 2 * 1 ∂(P.prod P) = (∫ ω, X ω ^ 2 ∂P) * ∫ _ω, (1 : ℝ) ∂P :=
    integral_prod_mul (fun ω ↦ X ω ^ 2) (fun _ ↦ (1 : ℝ))
  have i2 : ∫ p, 1 * X p.2 ^ 2 ∂(P.prod P) = (∫ _ω, (1 : ℝ) ∂P) * ∫ ω, X ω ^ 2 ∂P :=
    integral_prod_mul (fun _ ↦ (1 : ℝ)) (fun ω ↦ X ω ^ 2)
  have i3 : ∫ p, X p.1 * X p.2 ∂(P.prod P) = (∫ ω, X ω ∂P) * ∫ ω, X ω ∂P :=
    integral_prod_mul X X
  have j12 : Integrable (fun p : Ω × Ω ↦ X p.1 ^ 2 * 1 / 4 + 1 * X p.2 ^ 2 / 4) (P.prod P) :=
    (j1.div_const 4).add (j2.div_const 4)
  rw [integral_sub j12 (j3.div_const 2), integral_add (j1.div_const 4) (j2.div_const 4),
    integral_div, integral_div, integral_div, i1, i2, i3, variance_eq_sub hL2]
  simp only [Pi.pow_apply, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  ring

/-- [kallenberg2021], Theorem 5.18, necessity of the three series: an almost surely convergent
independent series satisfies (i), (ii) and (iii). -/
theorem three_series_of_ae_exists_tendsto [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (h : ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s)) :
    (∑' n, P {ω | 1 < |ξ n ω|}) < ∞ ∧
      (∃ s : ℝ, Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), ∫ ω, {ω | |ξ k ω| ≤ 1}.indicator (ξ k) ω ∂P)
        atTop (𝓝 s)) ∧
      Summable (fun n ↦ variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P) := by
  have hA : ∀ n, MeasurableSet {ω | 1 < |ξ n ω|} := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hξ n))
  have hindA : iIndepSet (fun n ↦ {ω | 1 < |ξ n ω|}) P :=
    (iIndepSet_iff_meas_biInter hA).mpr fun S ↦ hind.meas_biInter fun i _ ↦
      ⟨{x : ℝ | 1 < |x|}, measurableSet_lt measurable_const continuous_abs.measurable, rfl⟩
  have hzero : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ξ n ω) atTop (𝓝 0) := by
    filter_upwards [h] with ω ⟨s, hs⟩
    have h1 := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    simp only [Function.comp_apply, Finset.sum_range_succ_sub_sum, sub_self] at h1
    exact (tendsto_add_atTop_iff_nat 1).mp h1
  have h1 : (∑' n, P {ω | 1 < |ξ n ω|}) < ∞ := by
    by_contra hcon
    have hone := measure_limsup_eq_one hA hindA (not_lt_top_iff.mp hcon)
    have hzero' : P (limsup (fun n ↦ {ω | 1 < |ξ n ω|}) atTop) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hzero] with ω hω
      rw [mem_limsup_iff_frequently_mem, not_frequently]
      filter_upwards [hω.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
      have hn' : |ξ n ω| < 1 := by simpa [Real.dist_eq] using hn
      show ¬ (1 < |ξ n ω|)
      exact not_lt.mpr hn'.le
    rw [hzero'] at hone
    exact zero_ne_one hone
  have hη : ∀ n, {ω | |ξ n ω| ≤ 1}.indicator (ξ n) =
      ({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ n := fun n ↦ indicator_abs_le_one_eq_comp _
  have hηm : ∀ n, Measurable (({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ n) := fun n ↦
    measurable_indicator_abs_le_one.comp (hξ n)
  have hηind : iIndepFun (fun n ↦ ({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ n) P :=
    hind.comp _ fun _ ↦ measurable_indicator_abs_le_one
  have hBC := ae_eventually_notMem h1.ne
  have hconvη : ∀ᵐ ω ∂P, ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ k) ω) atTop (𝓝 s) := by
    filter_upwards [h, hBC] with ω hω hBCω
    refine exists_tendsto_sum_range_of_eventuallyEq ?_ hω
    filter_upwards [hBCω] with k hk
    have hk' : |ξ k ω| ≤ 1 := by simpa using hk
    simp [hk']
  obtain ⟨Q, hQ⟩ := exists_tendstoInDistribution_of_ae_exists_tendsto
    (S := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), (({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ k) ω)
    (fun n ↦ Finset.measurable_sum _ fun k _ ↦ hηm k) hconvη
  have hlimφ : ∀ t, Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1),
      (({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ k) ω)) t) atTop
      (𝓝 (charFun (Q : Measure ℝ) t)) := by
    intro t
    have := hQ.tendsto_charFun t
    rwa [Measure.map_id'] at this
  obtain ⟨δ, hδ, hprod⟩ := exists_pos_forall_half_le_prod_norm_charFun hηm hηind
    continuous_charFun.continuousAt (by simp [charFun_zero]) hlimφ
  have hsumD := summable_integral_min_sq_half_sub_of_le_prod hηm hδ hprod
  have h3 : Summable fun n ↦ variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P := by
    have heq : ∀ n, variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P =
        2 * ∫ (p : Ω × Ω), min ((((({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ n) p.1 -
          (({x : ℝ | |x| ≤ 1}.indicator id) ∘ ξ n) p.2) / 2) ^ 2) 1 ∂(P.prod P) := by
      intro n
      rw [hη n]
      exact variance_eq_two_mul_integral_min_sq_half_sub (hηm n)
        fun ω ↦ abs_indicator_abs_le_one_le _
    simp_rw [heq]
    exact hsumD.mul_left 2
  have h2 : ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      ∫ ω, {ω | |ξ k ω| ≤ 1}.indicator (ξ k) ω ∂P) atTop (𝓝 s) := by
    obtain ⟨ω, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ :=
      (h.and (ae_exists_tendsto_sum_sub_truncMean hξ hind h1.ne h3)).exists
    refine ⟨s₁ - s₂, (hs₁.sub hs₂).congr fun n ↦ ?_⟩
    rw [Finset.sum_sub_distrib]
    ring
  exact ⟨h1, h2, h3⟩

/-- `arctan` is `1`-Lipschitz. -/
theorem abs_arctan_sub_arctan_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have hd : ∀ z, HasDerivAt (fun z ↦ z - Real.arctan z) (1 - 1 / (1 + z ^ 2)) z :=
    fun z ↦ (hasDerivAt_id' z).sub (Real.hasDerivAt_arctan z)
  have hmono : Monotone fun z ↦ z - Real.arctan z := by
    refine monotone_of_deriv_nonneg (fun z ↦ (hd z).differentiableAt) fun z ↦ ?_
    rw [(hd z).deriv]
    have : 1 / (1 + z ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg z]
    linarith
  rcases le_total x y with hxy | hxy
  · have h1 := hmono hxy
    have h2 := Real.arctan_strictMono.monotone hxy
    simp only at h1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := hmono hxy
    have h2 := Real.arctan_strictMono.monotone hxy
    simp only at h1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Centering: if `S_n` converges in distribution and `S_n - B_n` converges almost surely for
real constants `B_n`, then `B_n` converges. -/
theorem exists_tendsto_of_tendstoInDistribution_of_ae_tendsto_sub [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) {B : ℕ → ℝ} {T : Ω → ℝ}
    (hT : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω - B n) atTop (𝓝 (T ω)))
    {Q : ProbabilityMeasure ℝ}
    (hQ : TendstoInDistribution S atTop (fun x : ℝ ↦ x) (fun _ ↦ P) (Q : Measure ℝ)) :
    ∃ b, Tendsto B atTop (𝓝 b) := by
  have hTm : AEMeasurable T P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ ((hS n).sub_const (B n)).aemeasurable) hT
  have hpi := Real.pi_pos
  have harc : ∀ x, |Real.arctan x| ≤ Real.pi / 2 := fun x ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hint : ∀ b, Integrable (fun ω ↦ Real.arctan (T ω + b)) P := fun b ↦
    Integrable.of_bound
      (Real.continuous_arctan.measurable.comp_aemeasurable (hTm.add_const b)).aestronglyMeasurable
      (Real.pi / 2) (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact harc _)
  have hintS : ∀ n, Integrable (fun ω ↦ Real.arctan (S n ω)) P := fun n ↦
    Integrable.of_bound (Real.continuous_arctan.measurable.comp (hS n)).aestronglyMeasurable
      (Real.pi / 2) (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact harc _)
  set h : ℝ → ℝ := fun b ↦ ∫ ω, Real.arctan (T ω + b) ∂P with hh
  have hcont : Continuous h :=
    continuous_of_dominated (fun b ↦ (hint b).aestronglyMeasurable)
      (fun b ↦ Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact harc _)
      (integrable_const _) (Eventually.of_forall fun ω ↦ by fun_prop)
  have hstrict : StrictMono h := by
    intro b b' hbb'
    have hg : ∀ ω, 0 < Real.arctan (T ω + b') - Real.arctan (T ω + b) := fun ω ↦
      sub_pos.mpr (Real.arctan_strictMono (by linarith))
    have hpos : 0 < ∫ ω, (Real.arctan (T ω + b') - Real.arctan (T ω + b)) ∂P := by
      rw [integral_pos_iff_support_of_nonneg (fun ω ↦ (hg ω).le) ((hint b').sub (hint b))]
      have hsupp : Function.support
          (fun ω ↦ Real.arctan (T ω + b') - Real.arctan (T ω + b)) = Set.univ := by
        ext ω
        simp [(hg ω).ne']
      rw [hsupp, measure_univ]
      exact zero_lt_one
    rw [integral_sub (hint b') (hint b)] at hpos
    simp only [hh]
    linarith
  have hlim_top : Tendsto h atTop (𝓝 (Real.pi / 2)) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := P)
      (F := fun b ω ↦ Real.arctan (T ω + b)) (f := fun _ ↦ Real.pi / 2) (fun _ ↦ Real.pi / 2)
      (Eventually.of_forall fun b ↦ (hint b).aestronglyMeasurable)
      (Eventually.of_forall fun b ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact harc _)
      (integrable_const _) (Eventually.of_forall fun ω ↦
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (tendsto_atTop_add_const_left atTop (T ω) tendsto_id))
    simpa using this
  have hlim_bot : Tendsto h atBot (𝓝 (-(Real.pi / 2))) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atBot) (μ := P)
      (F := fun b ω ↦ Real.arctan (T ω + b)) (f := fun _ ↦ -(Real.pi / 2)) (fun _ ↦ Real.pi / 2)
      (Eventually.of_forall fun b ↦ (hint b).aestronglyMeasurable)
      (Eventually.of_forall fun b ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact harc _)
      (integrable_const _) (Eventually.of_forall fun ω ↦
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (tendsto_atBot_add_const_left atBot (T ω) tendsto_id))
    simpa using this
  set A := ∫ x, Real.arctan x ∂(Q : Measure ℝ) with hA
  have hintQ : Integrable Real.arctan (Q : Measure ℝ) :=
    Integrable.of_bound Real.continuous_arctan.measurable.aestronglyMeasurable (Real.pi / 2)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact harc _)
  have hA_lt : A < Real.pi / 2 := by
    have hg : ∀ x, 0 < Real.pi / 2 - Real.arctan x := fun x ↦
      sub_pos.mpr (Real.arctan_lt_pi_div_two x)
    have hpos : 0 < ∫ x, (Real.pi / 2 - Real.arctan x) ∂(Q : Measure ℝ) := by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hg x).le) ((integrable_const _).sub hintQ)]
      have hsupp : Function.support (fun x ↦ Real.pi / 2 - Real.arctan x) = Set.univ := by
        ext x
        simp [(hg x).ne']
      rw [hsupp, measure_univ]
      exact zero_lt_one
    rw [integral_sub (integrable_const _) hintQ] at hpos
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hpos
    linarith
  have hA_gt : -(Real.pi / 2) < A := by
    have hg : ∀ x, 0 < Real.arctan x + Real.pi / 2 := fun x ↦ by
      linarith [Real.neg_pi_div_two_lt_arctan x]
    have hpos : 0 < ∫ x, (Real.arctan x + Real.pi / 2) ∂(Q : Measure ℝ) := by
      rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hg x).le) (hintQ.add (integrable_const _))]
      have hsupp : Function.support (fun x ↦ Real.arctan x + Real.pi / 2) = Set.univ := by
        ext x
        simp [(hg x).ne']
      rw [hsupp, measure_univ]
      exact zero_lt_one
    rw [integral_add hintQ (integrable_const _)] at hpos
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hpos
    linarith
  have hconvA : Tendsto (fun n ↦ ∫ ω, Real.arctan (S n ω) ∂P) atTop (𝓝 A) := by
    have := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hS n).aemeasurable) aemeasurable_id).mp hQ
      (BoundedContinuousFunction.ofNormedAddCommGroup Real.arctan Real.continuous_arctan
        (Real.pi / 2) fun x ↦ by rw [Real.norm_eq_abs]; exact harc x)
    simpa using this
  have hdiff : Tendsto (fun n ↦ ∫ ω, Real.arctan (S n ω) ∂P - h (B n)) atTop (𝓝 0) := by
    have heq : ∀ n, ∫ ω, Real.arctan (S n ω) ∂P - h (B n) =
        ∫ ω, (Real.arctan (S n ω) - Real.arctan (T ω + B n)) ∂P := fun n ↦
      (integral_sub (hintS n) (hint (B n))).symm
    simp_rw [heq]
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω ↦ Real.arctan (S n ω) - Real.arctan (T ω + B n)) (f := fun _ ↦ (0 : ℝ))
      (fun _ ↦ Real.pi) (fun n ↦ ((hintS n).sub (hint (B n))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have h1 := harc (S n ω)
        have h2 := harc (T ω + B n)
        calc |Real.arctan (S n ω) - Real.arctan (T ω + B n)|
            ≤ |Real.arctan (S n ω)| + |Real.arctan (T ω + B n)| := abs_sub _ _
          _ ≤ Real.pi := by linarith) ?_
    · simpa using this
    · filter_upwards [hT] with ω hω
      have h0 : Tendsto (fun n ↦ S n ω - B n - T ω) atTop (𝓝 0) := by
        simpa using hω.sub_const (T ω)
      refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using h0.abs)
      rw [Real.norm_eq_abs]
      calc |Real.arctan (S n ω) - Real.arctan (T ω + B n)| ≤ |S n ω - (T ω + B n)| :=
            abs_arctan_sub_arctan_le _ _
        _ = |S n ω - B n - T ω| := by ring_nf
  have hhB : Tendsto (fun n ↦ h (B n)) atTop (𝓝 A) := by
    have := hconvA.sub hdiff
    simpa using this
  obtain ⟨b₁, hb₁⟩ := (hlim_bot.eventually (gt_mem_nhds hA_gt)).exists
  obtain ⟨b₂, hb₂⟩ := (hlim_top.eventually (lt_mem_nhds hA_lt)).exists
  obtain ⟨bs, hbs⟩ : A ∈ Set.range h := intermediate_value_univ b₁ b₂ hcont ⟨hb₁.le, hb₂.le⟩
  refine ⟨bs, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
  · have hlt : h a < A := by rw [← hbs]; exact hstrict ha
    filter_upwards [hhB.eventually (lt_mem_nhds hlt)] with n hn
    exact hstrict.lt_iff_lt.mp hn
  · have hlt : A < h a := by rw [← hbs]; exact hstrict ha
    filter_upwards [hhB.eventually (gt_mem_nhds hlt)] with n hn
    exact hstrict.lt_iff_lt.mp hn

/-- [kallenberg2021], Theorem 5.18, convergence in distribution implies almost sure
convergence for independent series. -/
theorem ae_exists_tendsto_of_tendstoInDistribution [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    {Q : ProbabilityMeasure ℝ}
    (hQ : TendstoInDistribution (fun n ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)
      atTop (fun x : ℝ ↦ x) (fun _ ↦ P) (Q : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s) := by
  have hSm : ∀ n, Measurable fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω :=
    fun n ↦ Finset.measurable_sum _ fun k _ ↦ hξ k
  have hlimφ : ∀ t, Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ k ∈ Finset.range (n + 1),
      ξ k ω)) t) atTop (𝓝 (charFun (Q : Measure ℝ) t)) := by
    intro t
    have := hQ.tendsto_charFun t
    rwa [Measure.map_id'] at this
  obtain ⟨δ, hδ, hprod⟩ := exists_pos_forall_half_le_prod_norm_charFun hξ hind
    continuous_charFun.continuousAt (by simp [charFun_zero]) hlimφ
  have hsumD := summable_integral_min_sq_half_sub_of_le_prod hξ hδ hprod
  have hchoose : ∀ k, ∃ m : ℝ, ∫ ω, min (((ξ k ω - m) / 2) ^ 2) 1 ∂P ≤
      ∫ p, min (((ξ k p.1 - ξ k p.2) / 2) ^ 2) 1 ∂(P.prod P) := by
    intro k
    have hξk := hξ k
    have hint : Integrable (fun p : Ω × Ω ↦ min (((ξ k p.1 - ξ k p.2) / 2) ^ 2) 1)
        (P.prod P) :=
      Integrable.of_mem_Icc 0 1 (by fun_prop)
        (Eventually.of_forall fun p ↦ ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩)
    obtain ⟨x, hx⟩ := exists_le_integral hint.integral_prod_left
    refine ⟨ξ k x, ?_⟩
    calc ∫ ω, min (((ξ k ω - ξ k x) / 2) ^ 2) 1 ∂P
        = ∫ y, min (((ξ k x - ξ k y) / 2) ^ 2) 1 ∂P := by
          congr 1
          ext ω
          rw [show ((ξ k ω - ξ k x) / 2) ^ 2 = ((ξ k x - ξ k ω) / 2) ^ 2 by ring]
      _ ≤ ∫ x, ∫ y, min (((ξ k x - ξ k y) / 2) ^ 2) 1 ∂P ∂P := hx
      _ = ∫ p, min (((ξ k p.1 - ξ k p.2) / 2) ^ 2) 1 ∂(P.prod P) := (integral_prod _ hint).symm
  choose m hm using hchoose
  set ζ : ℕ → Ω → ℝ := fun k ω ↦ (ξ k ω - m k) / 2 with hζ_def
  have hζm : ∀ k, Measurable (ζ k) := fun k ↦ ((hξ k).sub_const _).div_const _
  have hζind : iIndepFun ζ P :=
    hind.comp (fun k x ↦ (x - m k) / 2) fun k ↦ (measurable_id.sub_const _).div_const _
  have hζsum : Summable fun k ↦ ∫ ω, min (ζ k ω ^ 2) 1 ∂P :=
    hsumD.of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one) hm
  have htail : (∑' k, P {ω | 1 < |ζ k ω|}) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal (∫ ω, min (ζ k ω ^ 2) 1 ∂P)) ?_
      (ENNReal.tsum_le_tsum fun k ↦ measure_one_lt_abs_le_ofReal_integral_min (hζm k))
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ integral_nonneg fun ω ↦ le_min (sq_nonneg _) zero_le_one) hζsum]
    exact ENNReal.ofReal_ne_top
  have hvar : Summable fun k ↦ variance ({ω | |ζ k ω| ≤ 1}.indicator (ζ k)) P :=
    hζsum.of_nonneg_of_le (fun k ↦ variance_nonneg _ _)
      fun k ↦ variance_indicator_abs_le_one_le_integral_min (hζm k)
  have hconvζ := ae_exists_tendsto_sum_sub_truncMean hζm hζind htail hvar
  set c : ℕ → ℝ := fun k ↦ ∫ ω', {ω | |ζ k ω| ≤ 1}.indicator (ζ k) ω' ∂P with hc_def
  set b : ℕ → ℝ := fun k ↦ m k + 2 * c k with hb_def
  have hconvSB : ∀ᵐ ω ∂P, ∃ s, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω -
      ∑ k ∈ Finset.range (n + 1), b k) atTop (𝓝 s) := by
    filter_upwards [hconvζ] with ω ⟨s, hs⟩
    refine ⟨2 * s, (hs.const_mul 2).congr fun n ↦ ?_⟩
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [hζ_def, hb_def]
    ring
  set T : Ω → ℝ := fun ω ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω -
    ∑ k ∈ Finset.range (n + 1), b k) with hT_def
  have hT : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω -
      ∑ k ∈ Finset.range (n + 1), b k) atTop (𝓝 (T ω)) := by
    filter_upwards [hconvSB] with ω ⟨s, hs⟩
    simp only [hT_def]
    rwa [hs.limUnder_eq]
  obtain ⟨β, hβ⟩ := exists_tendsto_of_tendstoInDistribution_of_ae_tendsto_sub
    (S := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)
    (B := fun n ↦ ∑ k ∈ Finset.range (n + 1), b k) hSm hT hQ
  filter_upwards [hT] with ω hω
  exact ⟨T ω + β, (hω.add hβ).congr fun n ↦ by ring⟩

end Kallenberg.Internal.LimitTheorems.ThreeSeries
