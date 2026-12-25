/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Auxiliary results ([kallenberg2021], 5.14, 5.15, 5.16, 5.20, 5.21, 5.22)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Series`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.LimitTheorems

/-- Increasing positive weights average a null sequence to zero. -/
theorem tendsto_weighted_increments_zero {b x : ℕ → ℝ}
    (hb : Monotone b) (hpos : ∀ n, 0 < b n) (htop : Tendsto b atTop atTop)
    (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range n, (b (k + 1) - b k) * x k) / b n)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n ↦ (b n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (ε / 2) (by positivity)
  let C := ∑ k ∈ Finset.range N, |(b (k + 1) - b k) * x k|
  have hC : Tendsto (fun n ↦ C / b n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul C
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hC (ε / 2) (by positivity)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  have hMn : M ≤ n := le_trans (le_max_right _ _) hn
  have htail : (∑ k ∈ Finset.Ico N n, |(b (k + 1) - b k) * x k|) ≤
      (b n - b N) * (ε / 2) := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico N n, (b (k + 1) - b k) * (ε / 2) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb (Nat.le_succ k)))]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hb (Nat.le_succ k)))
        simpa only [Real.dist_eq, sub_zero] using (hN k (Finset.mem_Ico.mp hk).1).le
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_Ico_sub _ hNn]
  have hbound : |(∑ k ∈ Finset.range n, (b (k + 1) - b k) * x k) / b n| ≤
      C / b n + ε / 2 := by
    rw [abs_div, abs_of_pos (hpos n)]
    apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hpos n).le).trans
    rw [← Finset.sum_range_add_sum_Ico _ hNn]
    calc
      _ ≤ (C + (b n - b N) * (ε / 2)) / b n :=
        div_le_div_of_nonneg_right (add_le_add le_rfl htail) (hpos n).le
      _ ≤ C / b n + ε / 2 := by
        rw [add_div]
        apply add_le_add le_rfl
        rw [div_le_iff₀ (hpos n)]
        nlinarith [hpos N]
  have hsmall : C / b n < ε / 2 :=
    lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq, sub_zero] using hM n hMn)
  simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs] using
    lt_of_le_of_lt hbound (by linarith)

/-- Kronecker's lemma for increasing positive weights and ordered series. -/
theorem kronecker_of_monotone {b a : ℕ → ℝ}
    (hb : Monotone b) (hpos : ∀ n, 0 < b n) (htop : Tendsto b atTop atTop)
    {s : ℝ} (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k / b k)
      atTop (𝓝 s)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), a k) / b n) atTop (𝓝 0) := by
  let S := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k / b k
  have hx : Tendsto (fun n ↦ S n - s) atTop (𝓝 0) := sub_self s ▸ hs.sub_const s
  have hw := tendsto_weighted_increments_zero hb hpos htop hx
  have hi : Tendsto (fun n ↦ b 0 * s / b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have heq (n : ℕ) : (∑ k ∈ Finset.range (n + 1), a k) / b n =
      (S n - s) - (∑ k ∈ Finset.range n, (b (k + 1) - b k) * (S k - s)) / b n
        + b 0 * s / b n := by
    have hab := Finset.sum_range_by_parts b (fun k ↦ a k / b k) (n + 1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hab
    have hcancel (k : ℕ) : b k * (a k / b k) = a k := mul_div_cancel₀ _ (hpos k).ne'
    simp_rw [hcancel] at hab
    change (∑ k ∈ Finset.range (n + 1), a k) = b n * S n -
      ∑ k ∈ Finset.range n, (b (k + 1) - b k) * S k at hab
    have htel : (∑ k ∈ Finset.range n, (b (k + 1) - b k) * s) = (b n - b 0) * s := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
    simp_rw [mul_sub, Finset.sum_sub_distrib, htel]
    change _ = (S n - s) - ((∑ k ∈ Finset.range n, (b (k + 1) - b k) * S k) -
      (b n - b 0) * s) / b n + b 0 * s / b n
    rw [hab]
    field_simp [(hpos n).ne']
    ring
  simpa only [sub_self, add_zero, heq] using (hx.sub hw).add hi

/-- Centered independent partial sums form a martingale in the natural filtration. -/
theorem martingale_partialSums {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hL1 : ∀ n, Integrable (ξ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0) :
    Martingale (fun n ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω)
      (Filtration.natural ξ (fun n ↦ (hξ n).stronglyMeasurable)) P := by
  let ℱ := Filtration.natural ξ (fun n ↦ (hξ n).stronglyMeasurable)
  have had : StronglyAdapted ℱ (fun n ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) := by
    intro n
    have hm : ∀ k ∈ Finset.range (n + 1), StronglyMeasurable[ℱ n] (ξ k) := by
      intro k hk
      exact (Filtration.stronglyAdapted_natural (fun n ↦ (hξ n).stronglyMeasurable) k).mono
        (ℱ.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    convert (Finset.stronglyMeasurable_sum _ hm) using 1
    ext ω
    simp
  apply martingale_of_condExp_sub_eq_zero_nat had
    (fun n ↦ integrable_finsetSum _ (fun k _ ↦ hL1 k))
  intro n
  have heq : (fun ω ↦ ∑ k ∈ Finset.range (n + 1 + 1), ξ k ω) -
      (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) = ξ (n + 1) := by
    ext ω
    simp [Finset.sum_range_succ]
  rw [heq]
  filter_upwards [hind.condExp_natural_ae_eq_of_lt
    (fun n ↦ (hξ n).stronglyMeasurable) (Nat.lt_succ_self n)] with ω hω
  simpa [ℱ, hmean] using hω

/-- Extended variance is additive for finite sums of independent square-integrable variables. -/
theorem evariance_finsetSum {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ}
    (hind : iIndepFun ξ P) (hL2 : ∀ i, MemLp (ξ i) 2 P) (s : Finset ι) :
    evariance (fun ω ↦ ∑ k ∈ s, ξ k ω) P = ∑ k ∈ s, evariance (ξ k) P := by
  rw [← ofReal_variance (memLp_finsetSum s (fun k _ ↦ hL2 k))]
  have hv := IndepFun.variance_sum (s := s) (fun k _ ↦ hL2 k)
    (fun i _ j _ hij ↦ hind.indepFun hij)
  have heq : (∑ k ∈ s, ξ k) = fun ω ↦ ∑ k ∈ s, ξ k ω := by ext ω; simp
  rw [heq] at hv
  rw [hv, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ variance_nonneg _ _)]
  exact Finset.sum_congr rfl fun k _ ↦ ofReal_variance (hL2 k)

/-- A centered real random variable has first absolute moment bounded by one plus its variance. -/
theorem eLpNorm_one_le_one_add_evariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) (hm : ∫ ω, X ω ∂P = 0) :
    eLpNorm X 1 P ≤ 1 + evariance X P := by
  rw [eLpNorm_one_eq_lintegral_enorm hX, evariance_eq_lintegral_ofReal, hm]
  simp only [sub_zero]
  calc
    _ ≤ ∫⁻ ω, (1 : ℝ≥0∞) + ENNReal.ofReal (X ω ^ 2) ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg (|X ω| - 1), sq_abs (X ω)]
    _ = _ := by rw [lintegral_add_left measurable_const]; simp

/-- Independent centered real series with finite extended variance sum converge almost surely. -/
theorem ae_converges_partialSums {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hL1 : ∀ n, Integrable (ξ n) P) (hmean : ∀ n, ∫ ω, ξ n ω ∂P = 0)
    (hvar : (∑' n, evariance (ξ n) P) < ∞) :
    ∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω) atTop (𝓝 s) := by
  have hL2 (n : ℕ) : MemLp (ξ n) 2 P :=
    (evariance_lt_top_iff_memLp (hξ n).aestronglyMeasurable).mp
      ((ENNReal.le_tsum n).trans_lt hvar)
  let R : ℝ≥0∞ := 1 + ∑' n, evariance (ξ n) P
  have hR : R ≠ ∞ := (ENNReal.add_lt_top.mpr ⟨by simp, hvar⟩).ne
  apply (martingale_partialSums hξ hind hL1 hmean).submartingale.exists_ae_tendsto_of_bdd
    (R := R.toNNReal)
  intro n
  rw [ENNReal.coe_toNNReal hR]
  refine (eLpNorm_one_le_one_add_evariance
    (memLp_finsetSum _ (fun k _ ↦ hL2 k)).aestronglyMeasurable ?_).trans ?_
  · rw [integral_finsetSum _ (fun k _ ↦ hL1 k)]
    simp [hmean]
  · rw [evariance_finsetSum hind hL2]
    exact add_le_add le_rfl (ENNReal.sum_le_tsum _)

/-- The square of a square-integrable real martingale is a submartingale. -/
theorem submartingale_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ P) (hL2 : ∀ n, MemLp (f n) 2 P) :
    Submartingale (fun n ω ↦ f n ω ^ 2) ℱ P := by
  refine ⟨fun n ↦ (hf.stronglyAdapted n).pow 2, ?_, fun n ↦ (hL2 n).integrable_sq⟩
  intro i j hij
  have hint : Integrable (fun ω ↦ ‖f j ω‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using (hL2 j).integrable_sq
  have hjensen := Integrable.norm_condExp_rpow_le (m := ℱ i) (by norm_num : (1 : ℝ) ≤ 2) hint
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hjensen
  filter_upwards [hjensen, hf.2 i j hij] with ω hω heq
  simpa only [heq] using hω

/-- The probability of crossing a strict absolute threshold is bounded by a uniform
second-moment bound for a square-integrable centered martingale. -/
theorem martingale_maximum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ P) (hL2 : ∀ n, MemLp (f n) 2 P)
    {V : ℝ≥0∞} (hb : ∀ n, ENNReal.ofReal (∫ ω, f n ω ^ 2 ∂P) ≤ V)
    {r : ℝ} (hr : 0 < r) :
    P {ω | ∃ n, r < |f n ω|} ≤ (ENNReal.ofReal r)⁻¹ ^ 2 * V := by
  let A : ℕ → Set Ω := fun n ↦ {ω | ∃ k ≤ n, r < |f k ω|}
  have hmono : Monotone A := fun n m hnm ω ⟨k, hk, hω⟩ ↦ ⟨k, hk.trans hnm, hω⟩
  have hset : {ω | ∃ n, r < |f n ω|} = ⋃ n, A n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, n, le_rfl, hn⟩, fun ⟨_, n, _, hn⟩ ↦ ⟨n, hn⟩⟩
  rw [hset, hmono.measure_iUnion]
  apply iSup_le
  intro n
  let ε : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have hε : (ε : ℝ≥0∞) = ENNReal.ofReal r ^ 2 := by
    rw [← ENNReal.ofReal_pow hr.le]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hmax := maximal_ineq (submartingale_sq hf hL2) (fun n ω ↦ sq_nonneg (f n ω))
    (ε := ε) n
  have hsub : A n ⊆ {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k ↦ f k ω ^ 2)} := by
    rintro ω ⟨k, hk, hω⟩
    apply le_trans (show (ε : ℝ) ≤ f k ω ^ 2 from by
      change r ^ 2 ≤ f k ω ^ 2
      nlinarith [sq_abs (f k ω)])
    exact Finset.le_sup' (f := fun k ↦ f k ω ^ 2) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hbound : (ε : ℝ≥0∞) * P (A n) ≤ V := by
    refine (mul_le_mul' le_rfl (measure_mono hsub)).trans (hmax.trans ?_)
    exact (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hL2 n).integrable_sq
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (f n ω)))).trans (hb n)
  rw [hε] at hbound
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have ht : ENNReal.ofReal r ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hd : P (A n) ≤ V / ENNReal.ofReal r ^ 2 :=
    (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hr0)) (Or.inl ht)).mpr
      (by simpa only [mul_comm] using hbound)
  simpa only [div_eq_mul_inv, ENNReal.inv_pow, mul_comm] using hd

/-- A convenient linear upper bound for the negative exponential on the unit interval. -/
theorem exp_neg_le_one_sub_half {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  rw [Real.exp_neg]
  calc
    _ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
    _ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 + x)]
      nlinarith

/-- A measurable function with values in the unit interval is integrable. -/
theorem integrable_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hm : Measurable X)
    (h0 : ∀ ω, 0 ≤ X ω) (h1 : ∀ ω, X ω ≤ 1) : Integrable X P := by
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 ω)] using h1 ω

/-- Independence bounds the Laplace transform of a sum of unit-interval variables. -/
theorem integral_exp_neg_sum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (h0 : ∀ n ω, 0 ≤ X n ω) (h1 : ∀ n ω, X n ω ≤ 1) (n : ℕ) :
    (∫ ω, Real.exp (-(∑ k ∈ Finset.range n, X k ω)) ∂P) ≤
      Real.exp (-(∑ k ∈ Finset.range n, ∫ ω, X k ω ∂P) / 2) := by
  have hi (k : ℕ) := integrable_unit_interval (P := P) (hm k) (h0 k) (h1 k)
  have he (k : ℕ) : Integrable (fun ω ↦ Real.exp (-X k ω)) P :=
    integrable_unit_interval ((hm k).neg.exp) (fun ω ↦ (Real.exp_pos _).le)
      (fun ω ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 k ω)))
  have hbound (k : ℕ) : (∫ ω, Real.exp (-X k ω) ∂P) ≤
      Real.exp (-(∫ ω, X k ω ∂P) / 2) := by
    calc
      _ ≤ ∫ ω, 1 - X k ω / 2 ∂P := integral_mono (he k)
        ((integrable_const 1).sub ((hi k).div_const 2))
        (fun ω ↦ exp_neg_le_one_sub_half (h0 k ω) (h1 k ω))
      _ = 1 - (∫ ω, X k ω ∂P) / 2 := by
        rw [integral_sub (integrable_const 1) ((hi k).div_const 2)]
        simp_rw [div_eq_mul_inv, integral_mul_const]
        simp
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(∫ ω, X k ω ∂P) / 2)]
  have hind' := hind.comp (fun (_ : ℕ) (x : ℝ) ↦ Real.exp (-x))
    (fun _ ↦ measurable_id.neg.exp)
  have hprod := (hind'.restrict (Finset.range n)).integral_fun_prod_eq_prod_integral
    (fun i ↦ ((hm i).neg.exp).aestronglyMeasurable)
  change (∫ ω, ∏ k : Finset.range n, Real.exp (-X k ω) ∂P) =
    ∏ k : Finset.range n, ∫ ω, Real.exp (-X k ω) ∂P at hprod
  have hc (g : ℕ → ℝ) : (∏ k : Finset.range n, g k) = ∏ k ∈ Finset.range n, g k :=
    Finset.prod_coe_sort (Finset.range n) g
  have hprod' : (∫ ω, ∏ k ∈ Finset.range n, Real.exp (-X k ω) ∂P) =
      ∏ k ∈ Finset.range n, ∫ ω, Real.exp (-X k ω) ∂P :=
    (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hc (fun k ↦ Real.exp (-X k ω)))).symm.trans
      (hprod.trans (hc (fun k ↦ ∫ ω, Real.exp (-X k ω) ∂P)))
  calc
    _ = ∏ k ∈ Finset.range n, ∫ ω, Real.exp (-X k ω) ∂P := by
      simpa only [← Real.exp_sum, Finset.sum_neg_distrib] using hprod'
    _ ≤ ∏ k ∈ Finset.range n, Real.exp (-(∫ ω, X k ω ∂P) / 2) :=
      Finset.prod_le_prod₀ (fun k _ ↦ integral_nonneg (fun ω ↦ (Real.exp_pos _).le))
        (fun k _ ↦ hbound k)
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- For independent unit-interval variables, almost sure summability implies summable means. -/
theorem summable_integral_of_ae_summable_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hind : iIndepFun X P)
    (h0 : ∀ n ω, 0 ≤ X n ω) (h1 : ∀ n ω, X n ω ≤ 1)
    (hs : ∀ᵐ ω ∂P, Summable (fun n ↦ X n ω)) :
    Summable (fun n ↦ ∫ ω, X n ω ∂P) := by
  let F := fun ω ↦ Real.exp (-(∑' n, X n ω))
  have hF : Integrable F P := integrable_unit_interval ((Measurable.tsum hm).neg.exp)
    (fun ω ↦ (Real.exp_pos _).le)
    (fun ω ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (tsum_nonneg (fun n ↦ h0 n ω))))
  have hFpos : 0 < ∫ ω, F ω ∂P := integral_exp_pos hF
  have hbound (n : ℕ) : (∫ ω, F ω ∂P) ≤
      Real.exp (-(∑ k ∈ Finset.range n, ∫ ω, X k ω ∂P) / 2) := by
    apply le_trans _ (integral_exp_neg_sum_le hm hind h0 h1 n)
    apply integral_mono_ae hF
      (integrable_unit_interval ((Finset.measurable_sum _ (fun k _ ↦ hm k)).neg.exp)
        (fun ω ↦ (Real.exp_pos _).le) (fun ω ↦ Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (Finset.sum_nonneg (fun k _ ↦ h0 k ω)))))
    filter_upwards [hs] with ω hω
    exact Real.exp_le_exp.mpr (neg_le_neg (hω.sum_le_tsum _ (fun k _ ↦ h0 k ω)))
  by_contra hns
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n ↦ integral_nonneg (h0 n))).mp hns
  have hz : Tendsto (fun n ↦ Real.exp (-(∑ k ∈ Finset.range n,
      ∫ ω, X k ω ∂P) / 2)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (ht.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  exact (not_le.mpr hFpos) (ge_of_tendsto hz (Filter.Eventually.of_forall hbound))

/-- Nonnegative real summability is equivalent to finiteness of the extended sum. -/
theorem summable_iff_tsum_ofReal_lt_top {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    Summable a ↔ (∑' n, ENNReal.ofReal (a n)) < ∞ := by
  refine ⟨Summable.tsum_ofReal_lt_top, fun h ↦ ?_⟩
  simpa only [ENNReal.toReal_ofReal (ha _)] using ENNReal.summable_toReal h.ne

/-- Summability of the means of nonnegative variables implies almost sure summability. -/
theorem ae_summable_of_summable_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hi : ∀ n, Integrable (X n) P)
    (h0 : ∀ n ω, 0 ≤ X n ω) (hs : Summable (fun n ↦ ∫ ω, X n ω ∂P)) :
    ∀ᵐ ω ∂P, Summable (fun n ↦ X n ω) := by
  have hfin : (∫⁻ ω, ∑' n, ENNReal.ofReal (X n ω) ∂P) ≠ ∞ := by
    rw [lintegral_tsum (fun n ↦ (hm n).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Filter.Eventually.of_forall (h0 _))]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum (fun n ↦ (hm n).ennreal_ofReal)) hfin] with ω hω
  exact (summable_iff_tsum_ofReal_lt_top (fun n ↦ h0 n ω)).mpr hω

/-- Truncating nonnegative terms at one does not change summability. -/
theorem summable_min_one_iff {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) :
    Summable (fun n ↦ min (a n) 1) ↔ Summable a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_nonneg_of_le
    (fun n ↦ le_min (h0 n) zero_le_one) (fun n ↦ min_le_left _ _)⟩
  apply h.congr_atTop
  filter_upwards [h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with n hn
  exact min_eq_left ((min_lt_iff.mp hn).resolve_right (lt_irrefl _)).le

/-- Distributional convergence gives a uniform bound on a fixed tail probability. -/
theorem exists_uniform_tail_bound {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) Q) :
    ∃ R : ℝ, ∀ n, P {ω | R < |X n ω|} ≤ (1 / 4 : ℝ≥0∞) := by
  let laws : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨P.map (X n), inferInstance⟩
  have hc : IsCompact (closure (Set.range laws)) :=
    h.tendsto.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) h.tendsto.isCompact_insert_range.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (1 / 4) (by norm_num)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨R, fun n ↦ ?_⟩
  have hlaw : P.map (X n) (Kᶜ) ≤ (1 / 4 : ℝ≥0∞) :=
    htail (laws n) ⟨laws n, ⟨n, rfl⟩, rfl⟩
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hK.isClosed.measurableSet.compl] at hlaw
  refine (measure_mono ?_).trans hlaw
  intro ω hω hmem
  exact (not_le.mpr hω) (by simpa only [Real.norm_eq_abs] using hR (X n ω) hmem)

/-- If a variable and its deterministic translate both have uniformly small tails,
the translating constants are bounded. -/
theorem bounded_shifts_of_tail_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    {R S : ℝ} (hR : ∀ n, P {ω | R < |X n ω|} ≤ (1 / 4 : ℝ≥0∞))
    (hS : ∀ n, P {ω | S < |X n ω + c n|} ≤ (1 / 4 : ℝ≥0∞)) :
    ∀ n, |c n| ≤ R + S := by
  intro n
  have hu : P ({ω | R < |X n ω|} ∪ {ω | S < |X n ω + c n|}) < 1 := by
    apply lt_of_le_of_lt (measure_union_le _ _)
    apply lt_of_le_of_lt (add_le_add (hR n) (hS n))
    rw [← ENNReal.add_div]
    norm_num [ENNReal.div_lt_iff]
  have hex : ∃ ω, ω ∉ ({ω | R < |X n ω|} ∪ {ω | S < |X n ω + c n|}) := by
    by_contra hno
    have heq : ({ω | R < |X n ω|} ∪ {ω | S < |X n ω + c n|}) = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true]
      exact Classical.byContradiction fun hω ↦ hno ⟨ω, hω⟩
    simp only [heq, measure_univ, lt_self_iff_false] at hu
  obtain ⟨ω, hω⟩ := hex
  have h₁ : |X n ω| ≤ R := le_of_not_gt (fun h₁ ↦ hω (Or.inl h₁))
  have h₂ : |X n ω + c n| ≤ S := le_of_not_gt (fun h₂ ↦ hω (Or.inr h₂))
  calc
    |c n| = |(X n ω + c n) - X n ω| := by congr 1; ring
    _ ≤ |X n ω + c n| + |X n ω| := abs_sub _ _
    _ ≤ R + S := by linarith

/-- A bounded monotone test function strictly distinguishes real translates of a law. -/
theorem strictMono_integral_arctan_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    StrictMono (fun a : ℝ ↦ ∫ ω, Real.arctan (X ω + a) ∂P) := by
  have hi (a : ℝ) : Integrable (fun ω ↦ Real.arctan (X ω + a)) P := by
    refine (integrable_const (Real.pi / 2)).mono'
      (Real.continuous_arctan.measurable.comp (hX.add_const a)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  intro a b hab
  have hp (ω : Ω) : 0 < Real.arctan (X ω + b) - Real.arctan (X ω + a) :=
    sub_pos.mpr (Real.arctan_strictMono (by linarith))
  have hpos : 0 < ∫ ω, Real.arctan (X ω + b) - Real.arctan (X ω + a) ∂P := by
    apply (integral_pos_iff_support_of_nonneg (fun ω ↦ (hp ω).le) ((hi b).sub (hi a))).mpr
    have hsupport : Function.support (fun ω ↦ Real.arctan (X ω + b) -
        Real.arctan (X ω + a)) = Set.univ := by
      ext ω
      simp only [Function.mem_support, ne_eq, (hp ω).ne', not_false_eq_true, Set.mem_univ]
    simp [hsupport]
  rw [integral_sub (hi b) (hi a)] at hpos
  linarith

/-- A real probability law has no nontrivial translation symmetry. -/
theorem eq_of_identDistrib_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {a b : ℝ} (h : IdentDistrib (fun ω ↦ X ω + a) (fun ω ↦ X ω + b) P P) : a = b := by
  apply (strictMono_integral_arctan_add (P := P) hX).injective
  exact (h.comp Real.continuous_arctan.measurable).integral_eq

end Kallenberg.Internal.LimitTheorems

