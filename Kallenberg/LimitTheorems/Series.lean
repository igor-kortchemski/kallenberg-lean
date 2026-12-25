/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Kallenberg.Internal.LimitTheorems.ImportsSeries

/-! # Convergence in `L^p` and random series

[kallenberg2021], 5.12 to 5.22.

Conventions: sequences are indexed from 0, and the first `n + 1` terms are summed over
`Finset.range (n + 1)`. Signed series are limits of these ordered partial sums, not unconditional
sums. Nonnegative series use extended nonnegative sums, or `Summable` for real terms. Mean zero
includes integrability. Extended variances keep infinite values in 5.15, 5.16 and 5.22; in 5.18 the
truncated variables are shown to be in `L²` before a real variance is used. Weak convergence in `L¹`
is convergence of integrals against every bounded test function. The converse in 5.13 is relative
sequential compactness: every subsequence has a weakly convergent further subsequence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Kallenberg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section LpConvergence

/-- [kallenberg2021], Theorem 5.12 (i)–(ii): under convergence in probability, convergence of the
differences in `Lᵖ` is equivalent to convergence of the norms to a finite norm. -/
theorem tendsto_eLpNorm_sub_iff_norm_convergence
    {ξ : ℕ → Ω → ℝ} {η : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hξ : ∀ n, Measurable (ξ n)) (hη : Measurable η)
    (hLp : ∀ n, MemLp (ξ n) (ENNReal.ofReal p) P)
    (hprob : TendstoInMeasure P ξ atTop η) :
    Tendsto (fun n ↦ eLpNorm (ξ n - η) (ENNReal.ofReal p) P) atTop (𝓝 0) ↔
      eLpNorm η (ENNReal.ofReal p) P < ∞ ∧
        Tendsto (fun n ↦ eLpNorm (ξ n) (ENNReal.ofReal p) P) atTop
          (𝓝 (eLpNorm η (ENNReal.ofReal p) P)) := by
  have hpq : 0 < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp
  simpa only [memLp_iff] using
    (Kallenberg.Internal.LimitTheorems.tendsto_eLpNorm_sub_iff_norm_convergence_of_tendstoInMeasure
      hpq ENNReal.ofReal_ne_top hξ hη hLp hprob)

/-- [kallenberg2021], Theorem 5.12 (i)–(iii): for every positive real exponent,
`Lᵖ` convergence under convergence in probability is equivalent to UI of the absolute powers. -/
theorem tendsto_eLpNorm_sub_iff_uniformIntegrable_abs_rpow
    {ξ : ℕ → Ω → ℝ} {η : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hξ : ∀ n, Measurable (ξ n)) (hη : Measurable η)
    (hLp : ∀ n, MemLp (ξ n) (ENNReal.ofReal p) P)
    (hprob : TendstoInMeasure P ξ atTop η) :
    Tendsto (fun n ↦ eLpNorm (ξ n - η) (ENNReal.ofReal p) P) atTop (𝓝 0) ↔
      UniformIntegrable (fun n ω ↦ |ξ n ω| ^ p) 1 P := by
  exact Kallenberg.Internal.LimitTheorems.tendsto_eLpNorm_sub_iff_uniformIntegrable_abs_rpow_aux
    hp hξ hη hLp hprob

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 5.12, converse: convergence in `Lᵖ` implies
convergence in probability for every positive real exponent. -/
theorem tendstoInMeasure_of_lp_convergence
    [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} {η : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (_hξ : ∀ n, Measurable (ξ n)) (_hη : Measurable η)
    (_hLp : ∀ n, MemLp (ξ n) (ENNReal.ofReal p) P)
    (hlim : Tendsto (fun n ↦ eLpNorm (ξ n - η) (ENNReal.ofReal p) P) atTop (𝓝 0)) :
    TendstoInMeasure P ξ atTop η := by
  exact tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hp).ne' hlim

end LpConvergence

section WeakL1Compactness

/-- [kallenberg2021], Lemma 5.13: a UI sequence has a subsequence with an integrable
measurable limit in the pairing with every essentially bounded real test function. -/
theorem exists_subsequence_weak_l1_of_uniformIntegrable
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n))
    (hUI : UniformIntegrable ξ 1 P) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ η : Ω → ℝ, Measurable η ∧ Integrable η P ∧
      ∀ g : Ω → ℝ, MemLp g ∞ P →
        Tendsto (fun n ↦ ∫ ω, ξ (φ n) ω * g ω ∂P) atTop (𝓝 (∫ ω, η ω * g ω ∂P)) := by
  exact Kallenberg.Internal.LimitTheorems.exists_subsequence_weak_l1_of_uniformIntegrable_aux hξ hUI

/-- [kallenberg2021], Lemma 5.13, footnote: relative sequential weak `L¹` compactness
of an integrable sequence implies UI, with compactness quantified over every subsequence. -/
theorem uniformIntegrable_of_subsequences_weak_l1
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hL1 : ∀ n, Integrable (ξ n) P)
    (hcompact : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ η : Ω → ℝ, Measurable η ∧ Integrable η P ∧
        ∀ g : Ω → ℝ, MemLp g ∞ P →
          Tendsto (fun n ↦ ∫ ω, ξ (ψ (φ n)) ω * g ω ∂P) atTop
            (𝓝 (∫ ω, η ω * g ω ∂P))) :
    UniformIntegrable ξ 1 P := by
  apply Kallenberg.Internal.LimitTheorems.uniformIntegrable_of_subsequences_uniformIntegrable_aux hL1
  intro ψ hψ
  obtain ⟨φ, hφ, η, hηm, hηi, hweak⟩ := hcompact ψ hψ
  refine ⟨φ, hφ, ?_⟩
  exact Kallenberg.Internal.LimitTheorems.uniformIntegrable_of_weak_l1_aux
    (fun n ↦ hξ (ψ (φ n))) hηm (fun n ↦ hL1 (ψ (φ n))) hηi hweak

end WeakL1Compactness

section PositiveSeries

/-- [kallenberg2021], Proposition 5.14: an independent nonnegative series is finite
almost surely exactly when the expectations truncated at one are summable. -/
theorem ae_tsum_nonneg_lt_top_iff_summable_truncated_expectation
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hpos : ∀ n, ∀ᵐ ω ∂P, 0 ≤ ξ n ω) :
    (∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω)) < ∞) ↔
      Summable (fun n ↦ ∫ ω, min (ξ n ω) 1 ∂P) := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ min (max (ξ n ω) 0) 1
  have hm (n : ℕ) : Measurable (Y n) := ((hξ n).max measurable_const).min measurable_const
  have h0 (n : ℕ) (ω : Ω) : 0 ≤ Y n ω := le_min (le_max_right _ _) zero_le_one
  have h1 (n : ℕ) (ω : Ω) : Y n ω ≤ 1 := min_le_right _ _
  have hi (n : ℕ) : Integrable (Y n) P := Internal.LimitTheorems.integrable_unit_interval
    (hm n) (h0 n) (h1 n)
  have he (n : ℕ) : (∫ ω, Y n ω ∂P) = ∫ ω, min (ξ n ω) 1 ∂P := by
    apply integral_congr_ae
    filter_upwards [hpos n] with ω hω
    simp only [Y, max_eq_left hω]
  have hindY : iIndepFun Y P := hind.comp
    (fun (_ : ℕ) (x : ℝ) ↦ min (max x 0) 1)
    (fun _ ↦ (measurable_id.max measurable_const).min measurable_const)
  constructor
  · intro hfin
    have hs : ∀ᵐ ω ∂P, Summable (fun n ↦ Y n ω) := by
      filter_upwards [hfin, ae_all_iff.mpr hpos] with ω hω hp
      have hs := (Internal.LimitTheorems.summable_iff_tsum_ofReal_lt_top hp).mpr hω
      apply hs.of_nonneg_of_le (fun n ↦ h0 n ω)
      intro n
      simpa only [Y, max_eq_left (hp n)] using min_le_left (ξ n ω) 1
    exact (Internal.LimitTheorems.summable_integral_of_ae_summable_unit hm hindY h0 h1 hs).congr he
  · intro hs
    have hsY : Summable (fun n ↦ ∫ ω, Y n ω ∂P) := hs.congr (fun n ↦ (he n).symm)
    filter_upwards [Internal.LimitTheorems.ae_summable_of_summable_integral hm hi h0 hsY,
      ae_all_iff.mpr hpos] with ω hω hp
    have heq : (fun n ↦ Y n ω) = (fun n ↦ min (ξ n ω) 1) := by
      funext n
      exact congrArg (fun x : ℝ ↦ min x 1) (max_eq_left (hp n))
    rw [heq] at hω
    exact (Internal.LimitTheorems.summable_iff_tsum_ofReal_lt_top hp).mp
      ((Internal.LimitTheorems.summable_min_one_iff hp).mp hω)

end PositiveSeries

section MaximumInequality

/-- [kallenberg2021], Lemma 5.15: the probability that some centered independent
partial sum exceeds a positive absolute threshold is bounded by the extended variance sum. -/
theorem kolmogorov_maximum_inequality
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hL1 : ∀ n, Integrable (ξ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    {r : ℝ} (hr : 0 < r) :
    P {ω | ∃ n : ℕ, r < |∑ k ∈ Finset.range (n + 1), ξ k ω|} ≤
      (ENNReal.ofReal r)⁻¹ ^ 2 * ∑' n, evariance (ξ n) P := by
  by_cases htop : (∑' n, evariance (ξ n) P) = ∞
  · simp [htop, ENNReal.mul_top, ENNReal.ofReal_ne_top]
  have hL2 (n : ℕ) : MemLp (ξ n) 2 P :=
    (evariance_lt_top_iff_memLp (hξ n).aestronglyMeasurable).mp
      ((ENNReal.le_tsum n).trans_lt (lt_top_iff_ne_top.mpr htop))
  apply Internal.LimitTheorems.martingale_maximum_le
    (Internal.LimitTheorems.martingale_partialSums hξ hind hL1 hmean)
    (fun n ↦ memLp_finsetSum _ (fun k _ ↦ hL2 k)) (r := r) ?_ hr
  intro n
  have hm : (∫ ω, ∑ k ∈ Finset.range (n + 1), ξ k ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun k _ ↦ hL1 k)]
    simp [hmean]
  rw [← variance_of_integral_eq_zero
    (memLp_finsetSum _ (fun k _ ↦ hL2 k)).aemeasurable hm,
    ofReal_variance (memLp_finsetSum _ (fun k _ ↦ hL2 k)),
    Internal.LimitTheorems.evariance_finsetSum hind hL2]
  exact ENNReal.sum_le_tsum _

end MaximumInequality

section VarianceCriterion

/-- [kallenberg2021], Lemma 5.16: finiteness of the extended variance sum for
independent centered variables implies almost sure convergence of the ordered partial sums. -/
theorem ae_series_converges_of_sum_variance_lt_top
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hL1 : ∀ n, Integrable (ξ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    (hvar : (∑' n, evariance (ξ n) P) < ∞) :
    ∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s) := by
  exact Internal.LimitTheorems.ae_converges_partialSums hξ hind hL1 hmean hvar

end VarianceCriterion

section SymmetricSeries

/-- [kallenberg2021], Theorem 5.17 (i)–(ii): for independent symmetric variables,
almost sure ordered-series convergence is equivalent to almost sure square summability. -/
theorem ae_symmetric_series_converges_iff_square_sum_finite
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P) :
    (∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s)) ↔
      (∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω ^ 2)) < ∞) := by
  exact ⟨Kallenberg.Internal.LimitTheorems.ThreeSeries.ae_tsum_sq_lt_top_of_ae_exists_tendsto hξ hind hsymm,
    Kallenberg.Internal.LimitTheorems.ThreeSeries.ae_exists_tendsto_of_ae_tsum_sq_lt_top hξ hind hsymm⟩

/-- [kallenberg2021], Theorem 5.17 (ii)–(iii): for independent symmetric variables,
almost sure square summability is equivalent to summability of truncated second moments. -/
theorem ae_square_sum_finite_iff_summable_truncated_second_moments
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P) :
    (∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω ^ 2)) < ∞) ↔
      Summable (fun n ↦ ∫ ω, min (ξ n ω ^ 2) 1 ∂P) := by
  have _ := hsymm
  exact Kallenberg.Internal.LimitTheorems.ThreeSeries.ae_tsum_sq_lt_top_iff_summable_integral_min hξ hind

/-- [kallenberg2021], Theorem 5.17, divergence supplement: failure of the equivalent
conditions forces the absolute partial sums to tend to infinity in probability. -/
theorem symmetric_partial_sums_diverge_in_probability
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hsymm : ∀ n, IdentDistrib (ξ n) (fun ω ↦ -ξ n ω) P P)
    (hfail : ¬ (∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (ξ n ω ^ 2)) < ∞)) :
    ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ P {ω | r < |∑ k ∈ Finset.range (n + 1), ξ k ω|}) atTop (𝓝 1) := by
  exact Kallenberg.Internal.LimitTheorems.ThreeSeries.tendsto_measure_lt_abs_sum_of_not_ae_tsum_sq_lt_top
    hξ hind hsymm hfail

end SymmetricSeries

end Kallenberg

/-- [kallenberg2021], Theorem 5.18, truncation convention: truncating a measurable
real variable to absolute value at most one gives an `L²` variable on a finite measure space. -/
theorem MeasureTheory.memLp_two_indicator_abs_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : Ω → ℝ} (hξ : Measurable ξ) :
    MemLp ({ω | |ξ ω| ≤ 1}.indicator ξ) 2 P := by
  refine MemLp.of_bound
    (hξ.indicator (measurableSet_le (continuous_abs.measurable.comp hξ)
      measurable_const)).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun ω ↦ by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · simpa only [Real.norm_eq_abs] using h
    · simp

/-- [kallenberg2021], Theorem 5.18, variance convention: the real variance of the
unit truncation represents its extended variance without a nonintegrability fallback. -/
theorem ProbabilityTheory.ofReal_variance_indicator_abs_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ξ : Ω → ℝ} (hξ : Measurable ξ) :
    ENNReal.ofReal (variance ({ω | |ξ ω| ≤ 1}.indicator ξ) P) =
      evariance ({ω | |ξ ω| ≤ 1}.indicator ξ) P := by
  exact ofReal_variance (MeasureTheory.memLp_two_indicator_abs_le_one hξ)

namespace Kallenberg

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section ThreeSeries

/-- [kallenberg2021], Theorem 5.18, distributional equivalence: an independent series
converges almost surely exactly when its partial sums converge in law to a real probability law. -/
theorem ae_series_converges_iff_tendstoInDistribution
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) :
    (∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s)) ↔
      ∃ Q : ProbabilityMeasure ℝ,
        TendstoInDistribution (fun n ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)
          atTop (fun x : ℝ ↦ x) (fun _ ↦ P) (Q : Measure ℝ) := by
  constructor
  · intro h
    exact Kallenberg.Internal.LimitTheorems.ThreeSeries.exists_tendstoInDistribution_of_ae_exists_tendsto
      (S := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)
      (fun n ↦ Finset.measurable_sum _ fun k _ ↦ hξ k) h
  · rintro ⟨Q, hQ⟩
    exact Kallenberg.Internal.LimitTheorems.ThreeSeries.ae_exists_tendsto_of_tendstoInDistribution
      hξ hind hQ

/-- [kallenberg2021], Theorem 5.18 (i)–(iii): almost sure convergence of an independent
series is equivalent to finite tail mass, ordered convergence of truncated means, and summable
truncated variances, whose `L²` validity is supplied by `memLp_two_indicator_abs_le_one`. -/
theorem ae_series_converges_iff_three_series
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) :
    (∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s)) ↔
      (∑' n, P {ω | 1 < |ξ n ω|}) < ∞ ∧
      (∃ s : ℝ, Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (n + 1), ∫ ω, {ω | |ξ k ω| ≤ 1}.indicator (ξ k) ω ∂P)
        atTop (𝓝 s)) ∧
      Summable (fun n ↦ variance ({ω | |ξ n ω| ≤ 1}.indicator (ξ n)) P) := by
  exact ⟨Kallenberg.Internal.LimitTheorems.ThreeSeries.three_series_of_ae_exists_tendsto hξ hind,
    fun ⟨h1, h2, h3⟩ ↦
      Kallenberg.Internal.LimitTheorems.ThreeSeries.ae_exists_tendsto_of_three_series hξ hind h1 h2 h3⟩

end ThreeSeries

section Symmetrization

/-- [kallenberg2021], Lemma 5.19: subtracting an independent copy yields the two
strict-tail probability bounds in terms of a median and the original absolute tail. -/
theorem symmetrization_median_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ ξ' : Ω → ℝ) (hξ : Measurable ξ) (hξ' : Measurable ξ')
    (hindep : IndepFun ξ ξ' P) (hident : IdentDistrib ξ ξ' P P)
    (m r : ℝ) (hr : 0 < r)
    (hm : max (P.real {ω | m < ξ ω}) (P.real {ω | ξ ω < m}) ≤ 1 / 2) :
    (1 / 2 : ℝ) * P.real {ω | r < |ξ ω - m|} ≤
      P.real {ω | r < |ξ ω - ξ' ω|} ∧
    P.real {ω | r < |ξ ω - ξ' ω|} ≤
      2 * P.real {ω | r / 2 < |ξ ω|} := by
  have preimage_Ioi (f : Ω → ℝ) (a : ℝ) :
      f ⁻¹' Set.Ioi a = {ω | a < f ω} := by ext; simp
  have preimage_Iio (f : Ω → ℝ) (a : ℝ) :
      f ⁻¹' Set.Iio a = {ω | f ω < a} := by ext; simp
  have preimage_Iic (f : Ω → ℝ) (a : ℝ) :
      f ⁻¹' Set.Iic a = {ω | f ω ≤ a} := by ext; simp
  have preimage_Ici (f : Ω → ℝ) (a : ℝ) :
      f ⁻¹' Set.Ici a = {ω | a ≤ f ω} := by ext; simp
  have preimage_inter (f g : Ω → ℝ) (s t : Set ℝ) :
      f ⁻¹' s ∩ g ⁻¹' t = {ω | f ω ∈ s ∧ g ω ∈ t} := by ext; simp
  have hm_gt : P.real {ω | m < ξ ω} ≤ 1 / 2 := (le_max_left _ _).trans hm
  have hm_lt : P.real {ω | ξ ω < m} ≤ 1 / 2 := (le_max_right _ _).trans hm
  have hpos : MeasurableSet {ω | m + r < ξ ω} := measurableSet_lt measurable_const hξ
  have hneg : MeasurableSet {ω | ξ ω < m - r} := measurableSet_lt hξ measurable_const
  have hle' : MeasurableSet {ω | ξ' ω ≤ m} := measurableSet_le hξ' measurable_const
  have hge' : MeasurableSet {ω | m ≤ ξ' ω} := measurableSet_le measurable_const hξ'
  have hAplus : MeasurableSet {ω | m + r < ξ ω ∧ ξ' ω ≤ m} := hpos.inter hle'
  have hAminus : MeasurableSet {ω | ξ ω < m - r ∧ m ≤ ξ' ω} := hneg.inter hge'
  have hidR_gt : P.real {ω | m < ξ ω} = P.real {ω | m < ξ' ω} := by
    simpa only [Measure.real, preimage_Ioi] using
      congrArg ENNReal.toReal (hident.measure_mem_eq (s := Set.Ioi m) measurableSet_Ioi)
  have hidR_lt : P.real {ω | ξ ω < m} = P.real {ω | ξ' ω < m} := by
    simpa only [Measure.real, preimage_Iio] using
      congrArg ENNReal.toReal (hident.measure_mem_eq (s := Set.Iio m) measurableSet_Iio)
  have hcompl_le : P.real {ω | m < ξ' ω} = 1 - P.real {ω | ξ' ω ≤ m} := by
    simpa only [Set.compl_ofPred, not_le] using probReal_compl_eq_one_sub (μ := P) hle'
  have hcompl_ge : P.real {ω | ξ' ω < m} = 1 - P.real {ω | m ≤ ξ' ω} := by
    simpa only [Set.compl_ofPred, not_le] using probReal_compl_eq_one_sub (μ := P) hge'
  have hhalf_le : (1 / 2 : ℝ) ≤ P.real {ω | ξ' ω ≤ m} := by
    rw [hidR_gt, hcompl_le] at hm_gt
    linarith
  have hhalf_ge : (1 / 2 : ℝ) ≤ P.real {ω | m ≤ ξ' ω} := by
    rw [hidR_lt, hcompl_ge] at hm_lt
    linarith
  have hfactor_plus : P.real {ω | m + r < ξ ω ∧ ξ' ω ≤ m} =
      P.real {ω | m + r < ξ ω} * P.real {ω | ξ' ω ≤ m} := by
    have h := hindep.measure_inter_preimage_eq_mul
      (Set.Ioi (m + r)) (Set.Iic m) measurableSet_Ioi measurableSet_Iic
    simpa only [Measure.real, ENNReal.toReal_mul, preimage_inter, preimage_Ioi,
      preimage_Iic, Set.mem_Ioi, Set.mem_Iic, Set.ofPred_and] using congrArg ENNReal.toReal h
  have hfactor_minus : P.real {ω | ξ ω < m - r ∧ m ≤ ξ' ω} =
      P.real {ω | ξ ω < m - r} * P.real {ω | m ≤ ξ' ω} := by
    have h := hindep.measure_inter_preimage_eq_mul
      (Set.Iio (m - r)) (Set.Ici m) measurableSet_Iio measurableSet_Ici
    simpa only [Measure.real, ENNReal.toReal_mul, preimage_inter, preimage_Iio,
      preimage_Ici, Set.mem_Iio, Set.mem_Ici, Set.ofPred_and] using congrArg ENNReal.toReal h
  have hplus_lower : (1 / 2 : ℝ) * P.real {ω | m + r < ξ ω} ≤
      P.real {ω | m + r < ξ ω ∧ ξ' ω ≤ m} := by
    rw [hfactor_plus]
    nlinarith [measureReal_nonneg (μ := P) (s := {ω | m + r < ξ ω})]
  have hminus_lower : (1 / 2 : ℝ) * P.real {ω | ξ ω < m - r} ≤
      P.real {ω | ξ ω < m - r ∧ m ≤ ξ' ω} := by
    rw [hfactor_minus]
    nlinarith [measureReal_nonneg (μ := P) (s := {ω | ξ ω < m - r})]
  have habs : {ω | r < |ξ ω - m|} =
      {ω | m + r < ξ ω} ∪ {ω | ξ ω < m - r} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_total 0 (ξ ω - m) with hnonneg | hnonpos
      · left
        rw [abs_of_nonneg hnonneg] at h
        linarith
      · right
        rw [abs_of_nonpos hnonpos] at h
        linarith
    · rintro (h | h)
      · rw [abs_of_nonneg (by linarith : 0 ≤ ξ ω - m)]
        linarith
      · rw [abs_of_nonpos (by linarith : ξ ω - m ≤ 0)]
        linarith
  have hdisj : Disjoint {ω | m + r < ξ ω} {ω | ξ ω < m - r} := by
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    change m + r < ξ ω at h₁
    change ξ ω < m - r at h₂
    linarith
  have hdisjA : Disjoint {ω | m + r < ξ ω ∧ ξ' ω ≤ m}
      {ω | ξ ω < m - r ∧ m ≤ ξ' ω} := by
    rw [Set.disjoint_left]
    rintro ω ⟨h₁, _⟩ ⟨h₂, _⟩
    linarith
  have hsplit : P.real {ω | r < |ξ ω - m|} =
      P.real {ω | m + r < ξ ω} + P.real {ω | ξ ω < m - r} := by
    rw [habs]
    exact measureReal_union hdisj hneg
  have hAsplit : P.real ({ω | m + r < ξ ω ∧ ξ' ω ≤ m} ∪
      {ω | ξ ω < m - r ∧ m ≤ ξ' ω}) =
      P.real {ω | m + r < ξ ω ∧ ξ' ω ≤ m} +
        P.real {ω | ξ ω < m - r ∧ m ≤ ξ' ω} :=
    measureReal_union hdisjA hAminus
  have hAsub : {ω | m + r < ξ ω ∧ ξ' ω ≤ m} ∪
      {ω | ξ ω < m - r ∧ m ≤ ξ' ω} ⊆ {ω | r < |ξ ω - ξ' ω|} := by
    rintro ω (h | h)
    · change r < |ξ ω - ξ' ω|
      rw [abs_of_pos (by linarith [h.1, h.2])]
      linarith [h.1, h.2]
    · change r < |ξ ω - ξ' ω|
      rw [abs_of_neg (by linarith [h.1, h.2])]
      linarith [h.1, h.2]
  have hleft : (1 / 2 : ℝ) * P.real {ω | r < |ξ ω - m|} ≤
      P.real {ω | r < |ξ ω - ξ' ω|} := by
    calc
      _ = (1 / 2 : ℝ) * (P.real {ω | m + r < ξ ω} +
          P.real {ω | ξ ω < m - r}) := by rw [← hsplit]
      _ = (1 / 2 : ℝ) * P.real {ω | m + r < ξ ω} +
          (1 / 2 : ℝ) * P.real {ω | ξ ω < m - r} := by ring
      _ ≤ P.real {ω | m + r < ξ ω ∧ ξ' ω ≤ m} +
          P.real {ω | ξ ω < m - r ∧ m ≤ ξ' ω} := add_le_add hplus_lower hminus_lower
      _ = P.real ({ω | m + r < ξ ω ∧ ξ' ω ≤ m} ∪
          {ω | ξ ω < m - r ∧ m ≤ ξ' ω}) := hAsplit.symm
      _ ≤ P.real {ω | r < |ξ ω - ξ' ω|} := measureReal_mono hAsub
  have hBsub : {ω | r < |ξ ω - ξ' ω|} ⊆
      {ω | r / 2 < |ξ ω|} ∪ {ω | r / 2 < |ξ' ω|} := by
    intro ω h
    by_cases hξlarge : r / 2 < |ξ ω|
    · exact Or.inl hξlarge
    · right
      have htri : |ξ ω - ξ' ω| ≤ |ξ ω| + |ξ' ω| := by
        simpa using abs_sub_le (ξ ω) 0 (ξ' ω)
      have hξsmall : |ξ ω| ≤ r / 2 := le_of_not_gt hξlarge
      change r < |ξ ω - ξ' ω| at h
      change r / 2 < |ξ' ω|
      linarith
  have hidR_abs : P.real {ω | r / 2 < |ξ ω|} = P.real {ω | r / 2 < |ξ' ω|} := by
    have h := (hident.comp continuous_abs.measurable).measure_mem_eq (s := Set.Ioi (r / 2)) measurableSet_Ioi
    simpa only [Measure.real, Function.comp_def, preimage_Ioi] using
      congrArg ENNReal.toReal h
  refine ⟨hleft, ?_⟩
  calc
    P.real {ω | r < |ξ ω - ξ' ω|} ≤
        P.real ({ω | r / 2 < |ξ ω|} ∪ {ω | r / 2 < |ξ' ω|}) :=
      measureReal_mono hBsub
    _ ≤ P.real {ω | r / 2 < |ξ ω|} + P.real {ω | r / 2 < |ξ' ω|} :=
      measureReal_union_le _ _
    _ = 2 * P.real {ω | r / 2 < |ξ ω|} := by rw [← hidR_abs]; ring

end Symmetrization

section Centering

/-- [kallenberg2021], Lemma 5.20: if variables and their deterministic translates
both converge in distribution, the translating constants have a finite real limit. -/
theorem centering_constants_converge
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {ξ : ℕ → Ω → ℝ} {η : Ω₁ → ℝ} {ζ : Ω₂ → ℝ} {c : ℕ → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hη : Measurable η) (hζ : Measurable ζ)
    (hlim : TendstoInDistribution ξ atTop η (fun _ ↦ P) P₁)
    (hshift : TendstoInDistribution (fun n ω ↦ ξ n ω + c n) atTop ζ (fun _ ↦ P) P₂) :
    ∃ a : ℝ, Tendsto c atTop (𝓝 a) := by
  obtain ⟨R, hR⟩ := Internal.LimitTheorems.exists_uniform_tail_bound hlim
  obtain ⟨S, hS⟩ := Internal.LimitTheorems.exists_uniform_tail_bound hshift
  have hbound := Internal.LimitTheorems.bounded_shifts_of_tail_bounds hR hS
  have hmem (n : ℕ) : c n ∈ Set.Icc (-(R + S)) (R + S) := abs_le.mp (hbound n)
  have hlaw {φ : ℕ → ℕ} {a : ℝ} (hφ : Tendsto φ atTop atTop)
      (ha : Tendsto (c ∘ φ) atTop (𝓝 a)) :
      P₁.map (fun ω ↦ η ω + a) = P₂.map ζ := by
    have hx : TendstoInDistribution (fun n ↦ ξ (φ n)) atTop η (fun _ ↦ P) P₁ :=
      ⟨fun n ↦ (hξ (φ n)).aemeasurable, hη.aemeasurable, hlim.tendsto.comp hφ⟩
    have hc : TendstoInMeasure P (fun n (_ : Ω) ↦ c (φ n)) atTop (fun _ ↦ a) :=
      tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (Filter.Eventually.of_forall (fun _ ↦ ha))
    have hsum := hx.add_of_tendstoInMeasure_const hc (fun _ ↦ aemeasurable_const)
    have hz : TendstoInDistribution (fun n ω ↦ ξ (φ n) ω + c (φ n)) atTop ζ
        (fun _ ↦ P) P₂ :=
      ⟨fun n ↦ ((hξ (φ n)).add_const _).aemeasurable, hζ.aemeasurable,
        hshift.tendsto.comp hφ⟩
    exact tendstoInDistribution_unique _ hsum hz
  obtain ⟨a, _, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨a, Filter.tendsto_of_subseq_tendsto (fun ψ hψ ↦ ?_)⟩
  obtain ⟨b, _, ρ, hρ, hb⟩ := isCompact_Icc.tendsto_subseq (fun n ↦ hmem (ψ n))
  have hab : a = b := Internal.LimitTheorems.eq_of_identDistrib_add hη
    ⟨(hη.add_const a).aemeasurable, (hη.add_const b).aemeasurable,
      (hlaw hφ.tendsto_atTop ha).trans (hlaw (hψ.comp hρ.tendsto_atTop) hb).symm⟩
  exact ⟨ρ, hab ▸ hb⟩

end Centering

section Kronecker

/-- [kallenberg2021], Lemma 5.21: ordered convergence of the power-weighted real
series implies that the correspondingly normalized partial sums tend to zero. -/
theorem kronecker_power_weighted_averages
    {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∃ s : ℝ, Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-c) * a k)
      atTop (𝓝 s)) :
    Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-c) * ∑ k ∈ Finset.range (n + 1), a k)
      atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := hsum
  have hb : Monotone (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ c) := by
    intro m n hmn
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1) hc.le
  have hp (n : ℕ) : 0 < ((n + 1 : ℕ) : ℝ) ^ c := Real.rpow_pos_of_pos (by positivity) _
  have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hrewrite (n : ℕ) : ((n + 1 : ℕ) : ℝ) ^ (-c) =
      (((n + 1 : ℕ) : ℝ) ^ c)⁻¹ := Real.rpow_neg (by positivity) _
  simp_rw [hrewrite, ← div_eq_inv_mul] at hs ⊢
  exact Internal.LimitTheorems.kronecker_of_monotone hb hp ht hs

end Kronecker

section WeightedVarianceCriterion

/-- [kallenberg2021], Corollary 5.22: a finite power-weighted extended variance sum
for independent centered variables forces the normalized partial sums to vanish almost surely. -/
theorem ae_power_weighted_averages_of_sum_variance_lt_top
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hL1 : ∀ n, Integrable (ξ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    {c : ℝ} (hc : 0 < c)
    (hvar : (∑' n, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-2 * c)) * evariance (ξ n) P) < ∞) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-c) * ∑ k ∈ Finset.range (n + 1), ξ k ω)
      atTop (𝓝 0) := by
  let w : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-c)
  have hw (n : ℕ) : w n ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (-2 * c) := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  have hm (n : ℕ) : (∫ ω, w n * ξ n ω ∂P) = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hv : (∑' n, evariance (fun ω ↦ w n * ξ n ω) P) < ∞ := by
    simpa only [evariance_mul, hw] using hvar
  have hs := ae_series_converges_of_sum_variance_lt_top
    (fun n ↦ measurable_const.mul (hξ n))
    (hind.comp (fun n x ↦ w n * x) (fun _ ↦ measurable_const.mul measurable_id))
    (fun n ↦ (hL1 n).const_mul (w n)) hm hv
  filter_upwards [hs] with ω hω
  exact kronecker_power_weighted_averages hc hω

end WeightedVarianceCriterion

end Kallenberg
