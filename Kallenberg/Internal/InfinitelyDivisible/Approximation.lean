/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Auxiliary results ([kallenberg2021], 7.2 and 7.4)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.Basic`. -/

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.style.longFile 2500

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace Nat

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-! ### Compound Poisson transforms and support -/

/-- The characteristic function of a compound Poisson law with finite characteristic measure. -/
private theorem charFun_compoundPoisson_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsFiniteMeasure ν] (u : E) :
    charFun ν.compoundPoisson u = cexp (charFun ν u - (ν.real Set.univ : ℂ)) := by
  rw [charFun_compoundPoisson]
  congr 1
  have hint : Integrable (fun x : E => cexp (⟪u, x⟫ * I)) ν := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    simp [Complex.norm_exp_ofReal_mul_I]
  have h1 : ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν =
      ∫ x, cexp (⟪u, x⟫ * I) ∂ν - ∫ _x, (1 : ℂ) ∂ν :=
    integral_sub hint (integrable_const 1)
  rw [h1]
  have h2 : ∫ x, cexp (⟪u, x⟫ * I) ∂ν = charFun ν u := by
    rw [charFun_apply]
    congr 1
    ext x
    rw [real_inner_comm]
  have h3 : ∫ _x : E, (1 : ℂ) ∂ν = (ν.real Set.univ : ℂ) := by
    rw [integral_const]
    simp [measureReal_def]
  rw [h2, h3]

/-- The characteristic function of a compound Poisson law with probability characteristic
measure is `exp (phi - 1)`. -/
private theorem charFun_compoundPoisson_prob {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsProbabilityMeasure ν] (u : E) :
    charFun ν.compoundPoisson u = cexp (charFun ν u - 1) := by
  rw [charFun_compoundPoisson_sub_one, measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

/-- The closed nonnegative orthant is closed under addition. -/
private theorem nonnegOrthant_add {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) :
    x + y ∈ nonnegOrthant d := by
  intro i
  simp only [PiLp.add_apply]
  exact add_nonneg (hx i) (hy i)

/-- The origin lies in the closed nonnegative orthant. -/
private theorem zero_mem_nonnegOrthant : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
  intro i
  simp

/-- The closed nonnegative orthant is measurable. -/
private theorem measurableSet_nonnegOrthant : MeasurableSet (nonnegOrthant d) :=
  Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet

/-- Convolution powers of a finite measure supported on the nonnegative orthant remain supported
there. -/
private theorem convPower_ae_mem_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ x ∂(ν.convPower n), x ∈ nonnegOrthant d := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      simp [zero_mem_nonnegOrthant]
  | succ n ih =>
      haveI := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, Measure.conv]
      rw [ae_map_iff (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (μ := (ν.convPower n).prod ν)
        (by fun_prop) (by simpa using measurableSet_nonnegOrthant)]
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_nonnegOrthant.preimage (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2))]
      filter_upwards [ih] with x hx
      filter_upwards [hν] with y hy
      exact nonnegOrthant_add hx hy

/-- The compound Poisson law with finite characteristic measure supported on the nonnegative
orthant is supported there. -/
private theorem compoundPoisson_ae_mem_nonnegOrthant {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) :
    ∀ᵐ x ∂ν.compoundPoisson, x ∈ nonnegOrthant d := by
  have hA : MeasurableSet (nonnegOrthant d) := measurableSet_nonnegOrthant
  have hterm (n : ℕ) : (ν.convPower n) (nonnegOrthant d)ᶜ = 0 := by
    have h := convPower_ae_mem_nonnegOrthant hν n
    rwa [ae_iff] at h
  have hcompl : (ν.compoundPoisson) (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.compoundPoisson, Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ hA.compl]
    simp_rw [Measure.smul_apply, smul_eq_mul, hterm, mul_zero]
    simp
  rwa [ae_iff]

/-- The Laplace transform of the convolution of two measures supported on the nonnegative
orthant factors. -/
private theorem integral_exp_conv_nonneg {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, Real.exp (-inner ℝ u x) ∂(μ₁.conv μ₂) =
      (∫ x, Real.exp (-inner ℝ u x) ∂μ₁) * (∫ x, Real.exp (-inner ℝ u x) ∂μ₂) := by
  rw [Measure.conv, integral_map
    (by fun_prop : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) (μ₁.prod μ₂))
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
      (Measure.map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) (μ₁.prod μ₂)))]
  have hfactor : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      Real.exp (-inner ℝ u (p.1 + p.2)) =
        Real.exp (-inner ℝ u p.1) * Real.exp (-inner ℝ u p.2) := by
    intro p
    rw [inner_add_right, neg_add, Real.exp_add]
  simp_rw [hfactor]
  exact integral_prod_mul (μ := μ₁) (ν := μ₂)
    (f := fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
    (g := fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u y))

/-- The Laplace transform of a convolution power of a finite measure supported on the nonnegative
orthant. -/
private theorem integral_exp_convPower_nonneg {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] {u : EuclideanSpace ℝ (Fin d)} (n : ℕ) :
    ∫ x, Real.exp (-inner ℝ u x) ∂(ν.convPower n) =
      (∫ x, Real.exp (-inner ℝ u x) ∂ν) ^ n := by
  induction n with
  | zero =>
      rw [Measure.convPower, integral_dirac, pow_zero]
      simp
  | succ n ih =>
      haveI := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, integral_exp_conv_nonneg (μ₁ := ν.convPower n) (μ₂ := ν) u, ih,
        pow_succ]

/-- The Laplace transform of a compound Poisson law with finite characteristic measure supported
on the nonnegative orthant. -/
private theorem laplaceTransform_compoundPoisson {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    laplaceTransform ν.compoundPoisson u = Real.exp (laplaceTransform ν u - ν.real Set.univ) := by
  have hprob := isProbabilityMeasure_compoundPoisson ν
  have hc : ENNReal.ofReal (Real.exp (-ν.real Set.univ)) ≠ 0 := by simp [Real.exp_pos]
  have hfin : IsFiniteMeasure
      (Measure.sum fun n : ℕ => ((n ! : ℝ≥0∞)⁻¹) • ν.convPower n) := by
    constructor
    have h := hprob.measure_univ
    rw [Measure.compoundPoisson, Measure.smul_apply, smul_eq_mul] at h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc] at h
    exact ENNReal.top_ne_one h
  have hsum_supp : ∀ᵐ x ∂(Measure.sum fun n : ℕ => ((n ! : ℝ≥0∞)⁻¹) • ν.convPower n),
      x ∈ nonnegOrthant d := by
    have hA : MeasurableSet (nonnegOrthant d) := measurableSet_nonnegOrthant
    have hsum_compl : (Measure.sum fun n : ℕ => ((n ! : ℝ≥0∞)⁻¹) • ν.convPower n)
        (nonnegOrthant d)ᶜ = 0 := by
      rw [Measure.sum_apply _ hA.compl]
      have hterm (n : ℕ) : (ν.convPower n) (nonnegOrthant d)ᶜ = 0 := by
        have h := convPower_ae_mem_nonnegOrthant hν n
        rwa [ae_iff] at h
      simp_rw [Measure.smul_apply, smul_eq_mul, hterm, mul_zero]
      simp
    rwa [ae_iff]
  have hI : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
      (Measure.sum fun n : ℕ => ((n ! : ℝ≥0∞)⁻¹) • ν.convPower n) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hsum_supp] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Kallenberg.Internal.LimitTheorems.inner_nonneg_of_nonneg hu hx))
  set A : ℝ := ∫ x, Real.exp (-inner ℝ u x) ∂ν
  rw [laplaceTransform, Measure.compoundPoisson, integral_smul_measure,
    integral_sum_measure hI]
  have hterm (n : ℕ) :
      ∫ x, Real.exp (-inner ℝ u x) ∂(((n ! : ℝ≥0∞)⁻¹) • ν.convPower n) = A ^ n / n ! := by
    rw [integral_smul_measure, integral_exp_convPower_nonneg (ν := ν) (u := u) n]
    simp [div_eq_inv_mul, A]
  rw [tsum_congr hterm]
  have hser : ∑' n : ℕ, A ^ n / n ! = Real.exp A := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hser, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simp only [smul_eq_mul]
  rw [← Real.exp_add]
  congr 1
  rw [laplaceTransform]
  ring

/-- Convolution powers of a probability measure are probability measures. -/
private theorem isProbabilityMeasure_convPower {E : Type*} [AddMonoid E] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (μ.convPower n) := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      infer_instance
  | succ n ih =>
      haveI := ih
      rw [Measure.convPower]
      infer_instance

/-- The compound Poisson law of an integer multiple of a probability measure is a convolution
power of its compound Poisson law. -/
private theorem compoundPoisson_smul_eq_convPower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (k : ℕ) :
    (((k : ℕ) : ℝ≥0∞) • ν).compoundPoisson = ν.compoundPoisson.convPower k := by
  haveI hfin_smul : IsFiniteMeasure (((k : ℕ) : ℝ≥0∞) • ν) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, measure_univ]
    exact ENNReal.mul_lt_top (by simp) ENNReal.one_lt_top
  haveI hprob1 : IsProbabilityMeasure (((k : ℕ) : ℝ≥0∞) • ν).compoundPoisson :=
    isProbabilityMeasure_compoundPoisson _
  haveI hprob_cp : IsProbabilityMeasure ν.compoundPoisson :=
    isProbabilityMeasure_compoundPoisson ν
  haveI hprob_rhs : IsProbabilityMeasure (ν.compoundPoisson.convPower k) :=
    isProbabilityMeasure_convPower ν.compoundPoisson k
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_compoundPoisson_sub_one, charFun_convPower, charFun_compoundPoisson_prob,
    ← Complex.exp_nat_mul]
  congr 1
  have hsmul_char : charFun (((k : ℕ) : ℝ≥0∞) • ν) u = (k : ℂ) * charFun ν u := by
    rw [charFun_apply, integral_smul_measure, charFun_apply]
    simp only [Complex.real_smul, ENNReal.toReal_natCast, Complex.ofReal_natCast]
  have hsmul_real : ((((k : ℕ) : ℝ≥0∞) • ν).real Set.univ : ℂ) = (k : ℂ) := by
    rw [measureReal_def, Measure.smul_apply, smul_eq_mul, measure_univ,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one, mul_one]
    norm_num
  rw [hsmul_char, hsmul_real]
  ring_nf

/-- Restricting a finite measure to the complement of the origin does not change its compound
Poisson law. -/
private theorem integral_eq_of_restrict_compl_singleton_zero {E : Type*} [MeasurableSpace E]
    [Zero E] [MeasurableSingletonClass E] {ν : Measure E} [IsFiniteMeasure ν]
    {f : E → ℂ} (hf0 : f 0 = 0) :
    ∫ x, f x ∂(ν.restrict {0}ᶜ) = ∫ x, f x ∂ν := by
  calc
    ∫ x, f x ∂(ν.restrict {0}ᶜ) = ∫ x in {0}ᶜ, f x ∂ν := rfl
    _ = ∫ x, Set.indicator ({0}ᶜ : Set E) f x ∂ν := by
      rw [integral_indicator (measurableSet_singleton (0 : E)).compl]
    _ = ∫ x, f x ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x = 0
      · simp [hx, hf0]
      · simp [hx]

/-- Removing the atom at the origin from the characteristic measure does not change its
compound Poisson law. -/
private theorem compoundPoisson_restrict_compl_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (ν : Measure E) [IsFiniteMeasure ν] :
    (ν.restrict {0}ᶜ).compoundPoisson = ν.compoundPoisson := by
  haveI hfin : IsFiniteMeasure (ν.restrict {0}ᶜ) := inferInstance
  haveI hprob1 : IsProbabilityMeasure (ν.restrict {0}ᶜ).compoundPoisson :=
    isProbabilityMeasure_compoundPoisson _
  haveI hprob2 : IsProbabilityMeasure ν.compoundPoisson := isProbabilityMeasure_compoundPoisson _
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_compoundPoisson, charFun_compoundPoisson]
  congr 1
  exact integral_eq_of_restrict_compl_singleton_zero (by simp)

/-! ### Comparison of products via logarithms -/

/-- A continuous function to `ℂ` is real iff its real part is the input. -/
private theorem tendsto_ofReal_iff {x : ℕ → ℝ} {z : ℂ} :
    Tendsto (fun n => (x n : ℂ)) atTop (𝓝 z) ↔
      Tendsto x atTop (𝓝 z.re) ∧ z.im = 0 := by
  constructor
  · intro h
    constructor
    · have hre := (Complex.continuous_re.tendsto z).comp h
      simpa [Function.comp_def] using hre
    · have him := (Complex.continuous_im.tendsto z).comp h
      have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 z.im) := by
        simpa [Function.comp_def] using him
      exact (tendsto_nhds_unique tendsto_const_nhds h0).symm
  · rintro ⟨hre, him⟩
    have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hz]
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt).tendsto.comp hre

/-- The second order bound for `log` on `[1/2, 1]`. -/
private theorem abs_log_sub_sub_one_le {a : ℝ} (ha : 1 / 2 ≤ a) :
    |Real.log a - (a - 1)| ≤ 2 * (1 - a) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h1 : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
  have h2 : 1 - a⁻¹ ≤ Real.log a := Real.one_sub_inv_le_log_of_pos ha0
  have hnonpos : Real.log a - (a - 1) ≤ 0 := by linarith
  rw [abs_of_nonpos hnonpos]
  have hbound : -(Real.log a - (a - 1)) ≤ (1 - a) ^ 2 / a := by
    have h3 : a⁻¹ - 1 = (1 - a) / a := by field_simp
    have h4 : -(Real.log a - (a - 1)) = -Real.log a - (1 - a) := by ring
    have h5 : -Real.log a - (1 - a) ≤ a⁻¹ - 1 - (1 - a) := by linarith
    have h6 : a⁻¹ - 1 - (1 - a) = (1 - a) ^ 2 / a := by
      rw [h3]
      field_simp
    rw [h4]
    exact h5.trans_eq h6
  calc
    -(Real.log a - (a - 1)) ≤ (1 - a) ^ 2 / a := hbound
    _ ≤ (1 - a) ^ 2 / (1 / 2) := by gcongr
    _ = 2 * (1 - a) ^ 2 := by ring

/-- If two nonnegative sequences are close up to a factor tending to zero, their negative
exponentials have the same limits. -/
private theorem tendsto_exp_neg_iff_tendsto_exp_neg_of_nonneg
    {A B ε : ℕ → ℝ}
    (hA : ∀ᶠ n in atTop, 0 ≤ A n) (hB : ∀ᶠ n in atTop, 0 ≤ B n)
    (hAB : ∀ᶠ n in atTop, A n ≤ B n)
    (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hR : ∀ᶠ n in atTop, B n - A n ≤ ε n * A n) :
    ∀ c : ℝ, Tendsto (fun n => Real.exp (-A n)) atTop (𝓝 c) ↔
      Tendsto (fun n => Real.exp (-B n)) atTop (𝓝 c) := by
  intro c
  have hall : ∀ᶠ n in atTop,
      (0 ≤ A n ∧ 0 ≤ B n ∧ A n ≤ B n ∧ 0 ≤ ε n ∧ B n - A n ≤ ε n * A n) :=
    hA.and (hB.and (hAB.and (hε0.and hR)))
  constructor
  · intro hlimA
    have hc0 : 0 ≤ c := by
      have hge : ∀ᶠ n in atTop, (0 : ℝ) ≤ Real.exp (-A n) :=
        Eventually.of_forall fun n => (Real.exp_pos _).le
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimA hge
    rcases eq_or_lt_of_le hc0 with hc | hcpos
    · subst hc
      have hA_top : Tendsto A atTop atTop := by
        rw [tendsto_atTop]
        intro M
        have hv : ∀ᶠ n in atTop, Real.exp (-A n) < Real.exp (-M) :=
          (tendsto_order.1 hlimA).2 (Real.exp (-M)) (Real.exp_pos _)
        filter_upwards [hv] with n hn
        have := Real.exp_lt_exp.mp hn
        linarith
      have hB_top : Tendsto B atTop atTop := tendsto_atTop_mono' atTop hAB hA_top
      have hexp : Tendsto (fun n => Real.exp (-B n)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hB_top)
      simpa using hexp
    · have hlog : Tendsto (fun n => -A n) atTop (𝓝 (Real.log c)) := by
        have h := (Real.continuousAt_log hcpos.ne').tendsto.comp hlimA
        simpa [Function.comp_def, Real.log_exp] using h
      have hA_conv : Tendsto A atTop (𝓝 (-Real.log c)) := by
        simpa using hlog.neg
      have hR0 : Tendsto (fun n => B n - A n) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n => ε n * A n) atTop (𝓝 0) := by
          have := hε.mul hA_conv
          simpa using this
        have hlower : ∀ᶠ n in atTop, (0 : ℝ) ≤ B n - A n := by
          filter_upwards [hall] with n h
          linarith
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul hlower hR
      have hB_conv : Tendsto B atTop (𝓝 (-Real.log c)) := by
        have := hA_conv.add hR0
        simpa [sub_add_cancel] using this
      have hnegB : Tendsto (fun n => -B n) atTop (𝓝 (Real.log c)) := by
        have := hB_conv.neg
        simpa using this
      have hexp : Tendsto (fun n => Real.exp (-B n)) atTop (𝓝 c) := by
        have := Real.continuous_exp.continuousAt.tendsto.comp hnegB
        simpa [Function.comp_def, Real.exp_log hcpos] using this
      simpa using hexp
  · intro hlimB
    have hc0 : 0 ≤ c := by
      have hge : ∀ᶠ n in atTop, (0 : ℝ) ≤ Real.exp (-B n) :=
        Eventually.of_forall fun n => (Real.exp_pos _).le
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimB hge
    rcases eq_or_lt_of_le hc0 with hc | hcpos
    · subst hc
      have hB_top : Tendsto B atTop atTop := by
        rw [tendsto_atTop]
        intro M
        have hv : ∀ᶠ n in atTop, Real.exp (-B n) < Real.exp (-M) :=
          (tendsto_order.1 hlimB).2 (Real.exp (-M)) (Real.exp_pos _)
        filter_upwards [hv] with n hn
        have := Real.exp_lt_exp.mp hn
        linarith
      have hεhalf : ∀ᶠ n in atTop, ε n < 1 / 2 :=
        hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hA_top : Tendsto A atTop atTop := by
        rw [tendsto_atTop]
        intro M
        have hBM : ∀ᶠ n in atTop, 2 * M ≤ B n := tendsto_atTop.1 hB_top (2 * M)
        filter_upwards [hBM, hall, hεhalf] with n hBMn h hεh
        nlinarith
      have hexp : Tendsto (fun n => Real.exp (-A n)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hA_top)
      simpa using hexp
    · have hlog : Tendsto (fun n => -B n) atTop (𝓝 (Real.log c)) := by
        have h := (Real.continuousAt_log hcpos.ne').tendsto.comp hlimB
        simpa [Function.comp_def, Real.log_exp] using h
      have hB_conv : Tendsto B atTop (𝓝 (-Real.log c)) := by
        simpa using hlog.neg
      have hR0 : Tendsto (fun n => B n - A n) atTop (𝓝 0) := by
        have hmul : Tendsto (fun n => ε n * B n) atTop (𝓝 0) := by
          have := hε.mul hB_conv
          simpa using this
        have hR' : ∀ᶠ n in atTop, B n - A n ≤ ε n * B n := by
          filter_upwards [hall] with n h
          have h1 : ε n * A n ≤ ε n * B n :=
            mul_le_mul_of_nonneg_left h.2.2.1 h.2.2.2.1
          linarith
        have hlower : ∀ᶠ n in atTop, (0 : ℝ) ≤ B n - A n := by
          filter_upwards [hall] with n h
          linarith
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul hlower hR'
      have hA_conv : Tendsto A atTop (𝓝 (-Real.log c)) := by
        have := hB_conv.sub hR0
        simpa [sub_sub_cancel] using this
      have hnegA : Tendsto (fun n => -A n) atTop (𝓝 (Real.log c)) := by
        have := hA_conv.neg
        simpa using this
      have hexp : Tendsto (fun n => Real.exp (-A n)) atTop (𝓝 c) := by
        have := Real.continuous_exp.continuousAt.tendsto.comp hnegA
        simpa [Function.comp_def, Real.exp_log hcpos] using this
      simpa using hexp

/-- Products of finite rows of numbers in `(0, 1]` and the exponentials of `a - 1` have the same
subsequential limits, provided `a` tends to `1` uniformly in the row. -/
private theorem tendsto_prod_iff_tendsto_prod_exp {m : ℕ → ℕ}
    (a : (n : ℕ) → Fin (m n) → ℝ)
    (ha_pos : ∀ᶠ n in atTop, ∀ j, 0 < a n j)
    (ha_le : ∀ n j, a n j ≤ 1)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hsmall : ∀ᶠ n in atTop, ∀ j, 1 - a n j ≤ ε n)
    (k : ℕ → ℕ) (hk : StrictMono k) (c : ℂ) :
    Tendsto (fun n => ((∏ j, a (k n) j : ℝ) : ℂ)) atTop (𝓝 c) ↔
    Tendsto (fun n => ∏ j, Complex.exp (((a (k n) j - 1 : ℝ) : ℂ))) atTop (𝓝 c) := by
  classical
  let A : ℕ → ℝ := fun n => ∑ j : Fin (m (k n)), (1 - a (k n) j)
  let B : ℕ → ℝ := fun n => ∑ j : Fin (m (k n)), -Real.log (a (k n) j)
  have ha_pos_k : ∀ᶠ n in atTop, ∀ j : Fin (m (k n)), 0 < a (k n) j :=
    hk.tendsto_atTop.eventually ha_pos
  have hsmall_k : ∀ᶠ n in atTop, ∀ j : Fin (m (k n)), 1 - a (k n) j ≤ ε (k n) :=
    hk.tendsto_atTop.eventually hsmall
  have hε_k : Tendsto (fun n => ε (k n)) atTop (𝓝 0) := hε.comp hk.tendsto_atTop
  have hprod_a : ∀ᶠ n in atTop,
      ((∏ j, a (k n) j : ℝ) : ℂ) = (Real.exp (-B n) : ℂ) := by
    filter_upwards [ha_pos_k] with n hn
    have h1 : (∏ j : Fin (m (k n)), a (k n) j) =
        Real.exp (∑ j, Real.log (a (k n) j)) := by
      calc
        (∏ j : Fin (m (k n)), a (k n) j) =
            ∏ j : Fin (m (k n)), Real.exp (Real.log (a (k n) j)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          exact (Real.exp_log (hn j)).symm
        _ = Real.exp (∑ j, Real.log (a (k n) j)) := (Real.exp_sum Finset.univ _).symm
    rw [h1]
    have hB : -B n = ∑ j : Fin (m (k n)), Real.log (a (k n) j) := by
      simp only [B, Finset.sum_neg_distrib, neg_neg]
    rw [hB]
  have hprod_exp (n : ℕ) :
      (∏ j : Fin (m (k n)), Complex.exp (((a (k n) j - 1 : ℝ) : ℂ))) =
        (Real.exp (-A n) : ℂ) := by
    simp_rw [← Complex.ofReal_exp]
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    have hsum : (∑ j : Fin (m (k n)), (a (k n) j - 1)) = -A n := by
      have hA' : A n = (m (k n) : ℝ) - ∑ j : Fin (m (k n)), a (k n) j := by
        simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hL : (∑ j : Fin (m (k n)), (a (k n) j - 1)) =
          (∑ j : Fin (m (k n)), a (k n) j) - (m (k n) : ℝ) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hA', hL]
      ring
    rw [hsum]
  have hA : ∀ᶠ n in atTop, 0 ≤ A n := by
    filter_upwards with n
    exact Finset.sum_nonneg fun j _ => by linarith [ha_le (k n) j]
  have hB : ∀ᶠ n in atTop, 0 ≤ B n := by
    filter_upwards [ha_pos_k] with n hn
    refine Finset.sum_nonneg fun j _ => ?_
    have hle : a (k n) j ≤ 1 := ha_le _ _
    have hlog : Real.log (a (k n) j) ≤ 0 := Real.log_nonpos (hn j).le hle
    linarith
  have hAB : ∀ᶠ n in atTop, A n ≤ B n := by
    filter_upwards [ha_pos_k] with n hn
    refine Finset.sum_le_sum fun j _ => ?_
    have h := Real.log_le_sub_one_of_pos (hn j)
    linarith
  have hR : ∀ᶠ n in atTop, B n - A n ≤ (2 * ε (k n)) * A n := by
    have hεhalf : ∀ᶠ n in atTop, ε (k n) < 1 / 2 :=
      hε_k.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [ha_pos_k, hsmall_k, hεhalf] with n hpos hsm hhalf
    have hsum : B n - A n =
        ∑ j : Fin (m (k n)), (-Real.log (a (k n) j) - (1 - a (k n) j)) := by
      simp only [B, A, Finset.sum_sub_distrib]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hahalf : (1 / 2 : ℝ) ≤ a (k n) j := by linarith [hpos j, hsm j, hhalf]
    have ha1 : a (k n) j ≤ 1 := ha_le _ _
    have hlog := abs_log_sub_sub_one_le hahalf
    have hlog' : -Real.log (a (k n) j) - (1 - a (k n) j) =
        |Real.log (a (k n) j) - (a (k n) j - 1)| := by
      rw [abs_of_nonpos (by linarith [Real.log_le_sub_one_of_pos (hpos j)])]
      ring
    rw [hlog']
    calc
      |Real.log (a (k n) j) - (a (k n) j - 1)| ≤ 2 * (1 - a (k n) j) ^ 2 := hlog
      _ ≤ 2 * ε (k n) * (1 - a (k n) j) := by
        have h1 : 0 ≤ 1 - a (k n) j := by linarith [ha_le (k n) j]
        have h2 : 1 - a (k n) j ≤ ε (k n) := hsm j
        nlinarith
  have hε2 : Tendsto (fun n => 2 * ε (k n)) atTop (𝓝 0) := by
    simpa using hε_k.const_mul 2
  have hiff : Tendsto (fun n => (Real.exp (-B n) : ℂ)) atTop (𝓝 c) ↔
      Tendsto (fun n => (Real.exp (-A n) : ℂ)) atTop (𝓝 c) := by
    rw [tendsto_ofReal_iff, tendsto_ofReal_iff]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨(tendsto_exp_neg_iff_tendsto_exp_neg_of_nonneg hA hB hAB hε2
        (Eventually.of_forall fun n => by linarith [hε0 (k n)]) hR c.re).mpr h, hc⟩
    · rintro ⟨h, hc⟩
      exact ⟨(tendsto_exp_neg_iff_tendsto_exp_neg_of_nonneg hA hB hAB hε2
        (Eventually.of_forall fun n => by linarith [hε0 (k n)]) hR c.re).mp h, hc⟩
  have hleft : Tendsto (fun n => ((∏ j, a (k n) j : ℝ) : ℂ)) atTop (𝓝 c) ↔
      Tendsto (fun n => (Real.exp (-B n) : ℂ)) atTop (𝓝 c) :=
    tendsto_congr' (hprod_a.mono fun n hn => hn)
  have hright : Tendsto (fun n => ∏ j, Complex.exp (((a (k n) j - 1 : ℝ) : ℂ))) atTop (𝓝 c) ↔
      Tendsto (fun n => (Real.exp (-A n) : ℂ)) atTop (𝓝 c) := by
    simp only [hprod_exp]
  rw [hleft, hright]
  exact hiff

/-- Real version of `tendsto_prod_iff_tendsto_prod_exp`. -/
private theorem tendsto_prod_iff_tendsto_prod_exp_real {m : ℕ → ℕ}
    (a : (n : ℕ) → Fin (m n) → ℝ)
    (ha_pos : ∀ᶠ n in atTop, ∀ j, 0 < a n j)
    (ha_le : ∀ n j, a n j ≤ 1)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, 0 ≤ ε n)
    (hsmall : ∀ᶠ n in atTop, ∀ j, 1 - a n j ≤ ε n)
    (k : ℕ → ℕ) (hk : StrictMono k) (z : ℝ) :
    Tendsto (fun n => ∏ j, a (k n) j) atTop (𝓝 z) ↔
    Tendsto (fun n => ∏ j, Real.exp (a (k n) j - 1)) atTop (𝓝 z) := by
  have hcast : ∀ n, ((∏ j, Real.exp (a (k n) j - 1) : ℝ) : ℂ) =
      ∏ j, Complex.exp (((a (k n) j - 1 : ℝ) : ℂ)) := by
    intro n
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact Complex.ofReal_exp _
  have h1 : Tendsto (fun n => ∏ j, a (k n) j) atTop (𝓝 z) ↔
      Tendsto (fun n => ((∏ j, a (k n) j : ℝ) : ℂ)) atTop (𝓝 (z : ℂ)) := by
    have h := tendsto_ofReal_iff (x := fun n => ∏ j, a (k n) j) (z := (z : ℂ))
    simpa using h.symm
  have h2 : Tendsto (fun n => ∏ j, Real.exp (a (k n) j - 1)) atTop (𝓝 z) ↔
      Tendsto (fun n => ∏ j, Complex.exp (((a (k n) j - 1 : ℝ) : ℂ))) atTop (𝓝 (z : ℂ)) := by
    have h := tendsto_ofReal_iff (x := fun n => ∏ j, Real.exp (a (k n) j - 1)) (z := (z : ℂ))
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true] at h
    rw [← h]
    simp_rw [hcast]
  rw [h1, h2]
  exact tendsto_prod_iff_tendsto_prod_exp a ha_pos ha_le ε hε hε0 hsmall k hk (z : ℂ)

/-! ### Transforms of row sums and 7.2(i) -/

/-- The image of a probability measure under an almost everywhere measurable map is a
probability measure. -/
private theorem isProbabilityMeasure_map_of_aemeasurable {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) := by
  constructor
  rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]
  simp

/-- The characteristic function of the law of a sum of independent random vectors is the product
of the characteristic functions of their laws. -/
private theorem charFun_eq_prod_of_hasLaw_sum {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω} {m : ℕ} {X : Fin m → Ω → E}
    (hX : ∀ j, AEMeasurable (X j) P) (hind : iIndepFun X P) {ν : Measure E}
    (hν : HasLaw (fun ω => ∑ j, X j ω) ν P) (u : E) :
    charFun ν u = ∏ j, charFun (P.map (X j)) u := by
  rw [← hν.map_eq, hind.charFun_map_fun_sum_eq_prod hX, Finset.prod_apply]

/-- The Laplace transform of the law of a sum of independent random vectors is the product of
the Laplace transforms of their laws. -/
private theorem laplaceTransform_eq_prod_of_hasLaw_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {m : ℕ}
    {X : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ j, AEMeasurable (X j) P) (hind : iIndepFun X P)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasLaw (fun ω => ∑ j, X j ω) ν P) (u : EuclideanSpace ℝ (Fin d)) :
    laplaceTransform ν u = ∏ j, laplaceTransform (P.map (X j)) u := by
  have hmap : ∀ j, ∫ ω, Real.exp (-inner ℝ u (X j ω)) ∂P =
      laplaceTransform (P.map (X j)) u := by
    intro j
    rw [laplaceTransform]
    exact (integral_map (f := fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
      (hX j) (by fun_prop)).symm
  calc
    laplaceTransform ν u = ∫ x, Real.exp (-inner ℝ u x) ∂(P.map (fun ω => ∑ j, X j ω)) := by
      rw [laplaceTransform, hν.map_eq]
    _ = ∫ ω, Real.exp (-inner ℝ u (∑ j, X j ω)) ∂P := by
      rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x))
        hν.aemeasurable (by fun_prop)]
    _ = ∫ ω, ∏ j, Real.exp (-inner ℝ u (X j ω)) ∂P := by
      congr 1
      ext ω
      rw [inner_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    _ = ∏ j, ∫ ω, Real.exp (-inner ℝ u (X j ω)) ∂P := by
      refine hind.integral_fun_prod_comp
        (f := fun (j : Fin m) (x : EuclideanSpace ℝ (Fin d)) => Real.exp (-inner ℝ u x)) hX ?_
      intro j
      exact (Real.continuous_exp.comp ((continuous_const.inner continuous_id).neg)).aestronglyMeasurable
    _ = ∏ j, laplaceTransform (P.map (X j)) u := by
      simp_rw [hmap]

/-- The characteristic function of a symmetric law is real. -/
private theorem charFun_eq_ofReal_re_of_map_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : μ.map (fun x => -x) = μ) (u : E) :
    charFun μ u = ((charFun μ u).re : ℂ) := by
  have hconj : charFun μ u = starRingEnd ℂ (charFun μ u) := by
    calc
      charFun μ u = charFun (μ.map (fun x => -x)) u := by rw [hμ]
      _ = ∫ x, cexp (⟪x, u⟫ * I) ∂(μ.map (fun x => -x)) := by rw [charFun_apply]
      _ = ∫ x, cexp (⟪x, -u⟫ * I) ∂μ := by
        rw [integral_map (by fun_prop) (by fun_prop)]
        congr 1
        ext x
        simp
      _ = charFun μ (-u) := by rw [charFun_apply]
      _ = starRingEnd ℂ (charFun μ u) := by simp [charFun_neg]
  exact (Complex.conj_eq_iff_re.mp hconj.symm).symm

/-- [kallenberg2021], Proposition 7.2(i): for a null array in the nonnegative orthant, the row
sums and those of the associated compound Poisson array are equivalent along subsequences. -/
theorem subseqEquiv_compoundPoisson_of_nonneg
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ' n j ω) (μ' n) P') :
    SubseqEquiv μ μ' := by
  classical
  -- Support of the individual laws.
  have hν_supp : ∀ n j, ∀ᵐ x ∂(P.map (ξ n j)), x ∈ nonnegOrthant d := by
    intro n j
    rw [ae_map_iff (hnull.measurable n j).aemeasurable
      (by simpa using measurableSet_nonnegOrthant)]
    exact hpos n j
  have hcp_supp : ∀ n j, ∀ᵐ x ∂((P.map (ξ n j)).compoundPoisson), x ∈ nonnegOrthant d := by
    intro n j
    haveI : IsProbabilityMeasure (P.map (ξ n j)) :=
      isProbabilityMeasure_map_of_aemeasurable (hnull.measurable n j).aemeasurable
    exact compoundPoisson_ae_mem_nonnegOrthant (hν_supp n j)
  have hξ'_supp : ∀ n j, ∀ᵐ ω' ∂P', ξ' n j ω' ∈ nonnegOrthant d := by
    intro n j
    have hme : Measurable fun x : EuclideanSpace ℝ (Fin d) => x ∈ nonnegOrthant d := by
      simpa using measurableSet_nonnegOrthant
    exact ((hlaw n j).ae_iff hme).mpr (hcp_supp n j)
  -- Support of the row laws.
  have hμ_supp : ∀ n, ∀ᵐ x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d := by
    intro n
    rw [← (hμ n).map_eq]
    refine (ae_map_iff (hμ n).aemeasurable (by simpa using measurableSet_nonnegOrthant)).mpr ?_
    filter_upwards [eventually_all.2 fun j : Fin (m n) => hpos n j] with ω hω
    intro i
    have hcoord : (∑ j, ξ n j ω) i = ∑ j, (ξ n j ω) i := by simp
    rw [hcoord]
    exact Finset.sum_nonneg fun j _ => hω j i
  have hμ'_supp : ∀ n, ∀ᵐ x ∂(μ' n : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d := by
    intro n
    rw [← (hμ' n).map_eq]
    refine (ae_map_iff (hμ' n).aemeasurable (by simpa using measurableSet_nonnegOrthant)).mpr ?_
    filter_upwards [eventually_all.2 fun j : Fin (m n) => hξ'_supp n j] with ω' hω'
    intro i
    have hcoord : (∑ j, ξ' n j ω') i = ∑ j, (ξ' n j ω') i := by simp
    rw [hcoord]
    exact Finset.sum_nonneg fun j _ => hω' j i
  -- Pointwise equivalence of Laplace transforms on the orthant.
  have key : ∀ (u : EuclideanSpace ℝ (Fin d)), u ∈ nonnegOrthant d →
      ∀ (k : ℕ → ℕ), StrictMono k → ∀ z : ℝ,
        Tendsto (fun n => laplaceTransform (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u)
          atTop (𝓝 z) ↔
        Tendsto (fun n => laplaceTransform (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u)
          atTop (𝓝 z) := by
    intro u hu k hk z
    let L : (n : ℕ) → Fin (m n) → ℝ := fun n j => laplaceTransform (P.map (ξ n j)) u
    have hL_le : ∀ n j, L n j ≤ 1 := fun n j =>
      Kallenberg.Internal.LimitTheorems.MeasureTheory.laplaceTransform_map_le_one
        (hnull.measurable n j).aemeasurable (hpos n j) hu
    have hsup_le_one (n : ℕ) : (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≤ 1 := by
      refine iSup_le fun j => ?_
      calc
        (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P :=
          lintegral_mono fun ω => min_le_right _ _
        _ = 1 := by simp
    have hsup_ne_top (n : ℕ) : (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (hsup_le_one n) ENNReal.one_lt_top)
    let ε : ℕ → ℝ := fun n =>
      2 * max 1 ‖u‖ * (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal
    have hε0 : ∀ n, 0 ≤ ε n := fun n => by
      have hsup : 0 ≤ (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := ENNReal.toReal_nonneg
      positivity
    have hε : Tendsto ε atTop (𝓝 0) := by
      have hreal : Tendsto (fun n => (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal)
          atTop (𝓝 0) :=
        (ENNReal.tendsto_toReal_zero_iff hsup_ne_top).mpr hnull.tendsto_iSup_lintegral
      simpa [ε] using hreal.const_mul (2 * max 1 ‖u‖)
    have hsmall : ∀ᶠ n in atTop, ∀ j : Fin (m n), 1 - L n j ≤ ε n := by
      filter_upwards with n j
      have hd := Kallenberg.Internal.LimitTheorems.MeasureTheory.one_sub_laplaceTransform_map_le
        (hnull.measurable n j).aemeasurable (hpos n j) hu
      rw [Kallenberg.Internal.LimitTheorems.MeasureTheory.integral_min_norm_one_eq_toReal
        (hnull.measurable n j).aemeasurable] at hd
      have hmono : (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal ≤
          (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal :=
        ENNReal.toReal_mono (hsup_ne_top n)
          (le_iSup (fun j : Fin (m n) => (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P : ℝ≥0∞)) j)
      have hC : 0 ≤ 2 * max 1 ‖u‖ := by positivity
      calc
        1 - L n j ≤ 2 * max 1 ‖u‖ * (∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal := hd
        _ ≤ 2 * max 1 ‖u‖ * (⨆ j, ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P).toReal :=
          mul_le_mul_of_nonneg_left hmono hC
        _ = ε n := rfl
    have hL_pos : ∀ᶠ n in atTop, ∀ j : Fin (m n), 0 < L n j := by
      have hεlt : ∀ᶠ n in atTop, ε n < 1 :=
        hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hsmall, hεlt] with n hsm hlt j
      linarith [hsm j, hL_le n j]
    have hμ_eq (n : ℕ) :
        laplaceTransform (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = ∏ j, L n j :=
      laplaceTransform_eq_prod_of_hasLaw_sum
        (fun j => (hnull.measurable n j).aemeasurable) (hnull.iIndepFun_row n) (hμ n) u
    have hμ'_eq (n : ℕ) :
        laplaceTransform (μ' n : Measure (EuclideanSpace ℝ (Fin d))) u =
          ∏ j, Real.exp (L n j - 1) := by
      have hprod := laplaceTransform_eq_prod_of_hasLaw_sum
        (X := ξ' n) (fun j => (hlaw n j).aemeasurable) (hindep n) (hμ' n) u
      rw [hprod]
      refine Finset.prod_congr rfl fun j _ => ?_
      haveI : IsProbabilityMeasure (P.map (ξ n j)) :=
        isProbabilityMeasure_map_of_aemeasurable (hnull.measurable n j).aemeasurable
      rw [(hlaw n j).map_eq, laplaceTransform_compoundPoisson (hν_supp n j) hu]
      have hreal : (P.map (ξ n j)).real Set.univ = 1 := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [hreal]
    have hiff := tendsto_prod_iff_tendsto_prod_exp_real (m := m) L hL_pos hL_le ε hε hε0 hsmall k hk z
    rw [show (fun n => laplaceTransform (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u) =
        fun n => ∏ j, L (k n) j from funext fun n => hμ_eq (k n),
      show (fun n => laplaceTransform (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u) =
        fun n => ∏ j, Real.exp (L (k n) j - 1) from funext fun n => hμ'_eq (k n)]
    exact hiff
  -- Conclude by the Laplace continuity theorem.
  intro k hk ρ
  constructor
  · intro hμk
    have hρsupp : ∀ᵐ x ∂(ρ : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d :=
      ProbabilityMeasure.ae_mem_of_tendsto_of_isClosed hμk
        Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (fun n => hμ_supp (k n))
    rw [Kallenberg.weak_convergence_iff_laplace (μ ∘ k) ρ (fun n => hμ_supp (k n)) hρsupp] at hμk
    rw [Kallenberg.weak_convergence_iff_laplace (μ' ∘ k) ρ (fun n => hμ'_supp (k n)) hρsupp]
    intro u hu
    exact (key u hu k hk (laplaceTransform (ρ : Measure (EuclideanSpace ℝ (Fin d))) u)).mp (hμk u hu)
  · intro hμ'k
    have hρsupp : ∀ᵐ x ∂(ρ : Measure (EuclideanSpace ℝ (Fin d))), x ∈ nonnegOrthant d :=
      ProbabilityMeasure.ae_mem_of_tendsto_of_isClosed hμ'k
        Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (fun n => hμ'_supp (k n))
    rw [Kallenberg.weak_convergence_iff_laplace (μ' ∘ k) ρ (fun n => hμ'_supp (k n)) hρsupp] at hμ'k
    rw [Kallenberg.weak_convergence_iff_laplace (μ ∘ k) ρ (fun n => hμ_supp (k n)) hρsupp]
    intro u hu
    exact (key u hu k hk (laplaceTransform (ρ : Measure (EuclideanSpace ℝ (Fin d))) u)).mpr (hμ'k u hu)

/-- [kallenberg2021], Proposition 7.2(ii): the same for a null array of symmetric vectors. -/
theorem subseqEquiv_compoundPoisson_of_symmetric
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hnull : IsNullArray ξ P)
    (hsymm : ∀ n j, IdentDistrib (ξ n j) (fun ω ↦ -ξ n j ω) P P)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ' n j ω) (μ' n) P') :
    SubseqEquiv μ μ' := by
  classical
  have hmap_neg : ∀ n j, (P.map (ξ n j)).map (fun x => -x) = P.map (ξ n j) := by
    intro n j
    calc
      (P.map (ξ n j)).map (fun x => -x) = P.map ((fun x => -x) ∘ ξ n j) := by
        rw [Measure.map_map (by fun_prop) (hnull.measurable n j)]
      _ = P.map (fun ω => -ξ n j ω) := rfl
      _ = P.map (ξ n j) := (hsymm n j).map_eq.symm
  have hchar_real : ∀ (n : ℕ) (j : Fin (m n)) (u : EuclideanSpace ℝ (Fin d)),
      charFun (P.map (ξ n j)) u = ((charFun (P.map (ξ n j)) u).re : ℂ) := by
    intro n j u
    haveI : IsProbabilityMeasure (P.map (ξ n j)) :=
      isProbabilityMeasure_map_of_aemeasurable (hnull.measurable n j).aemeasurable
    exact charFun_eq_ofReal_re_of_map_neg (hmap_neg n j) u
  have key : ∀ (u : EuclideanSpace ℝ (Fin d)) (k : ℕ → ℕ), StrictMono k → ∀ c : ℂ,
      Tendsto (fun n => charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u) atTop (𝓝 c) ↔
      Tendsto (fun n => charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u) atTop (𝓝 c) := by
    intro u k hk c
    let a : (n : ℕ) → Fin (m n) → ℝ := fun n j => (charFun (P.map (ξ n j)) u).re
    have ha_real : ∀ n j, charFun (P.map (ξ n j)) u = (a n j : ℂ) :=
      fun n j => hchar_real n j u
    have hchar_small : Tendsto (fun n => ⨆ j, ‖1 - charFun (P.map (ξ n j)) u‖) atTop (𝓝 0) :=
      (Kallenberg.isNullArray_iff_tendsto_iSup_norm_one_sub_charFun
        hnull.measurable hnull.iIndepFun_row).mp hnull u
    let ε : ℕ → ℝ := fun n => max 0 (⨆ j, ‖1 - charFun (P.map (ξ n j)) u‖)
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa [ε] using (tendsto_const_nhds (x := (0 : ℝ))).max hchar_small
    have hε0 : ∀ n, 0 ≤ ε n := fun n => le_max_left _ _
    have hsmall : ∀ᶠ n in atTop, ∀ j : Fin (m n), 1 - a n j ≤ ε n := by
      filter_upwards with n j
      have hnorm : |1 - a n j| = ‖1 - charFun (P.map (ξ n j)) u‖ := by
        rw [ha_real n j]
        have hcast : (1 : ℂ) - (a n j : ℂ) = ((1 - a n j : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      calc
        1 - a n j ≤ |1 - a n j| := le_abs_self _
        _ = ‖1 - charFun (P.map (ξ n j)) u‖ := hnorm
        _ ≤ ⨆ j, ‖1 - charFun (P.map (ξ n j)) u‖ :=
          le_ciSup (Set.finite_range (fun j : Fin (m n) => ‖1 - charFun (P.map (ξ n j)) u‖)).bddAbove j
        _ ≤ ε n := le_max_right _ _
    have ha_le : ∀ n j, a n j ≤ 1 := by
      intro n j
      haveI : IsProbabilityMeasure (P.map (ξ n j)) :=
        isProbabilityMeasure_map_of_aemeasurable (hnull.measurable n j).aemeasurable
      have hnorm : ‖charFun (P.map (ξ n j)) u‖ ≤ 1 := norm_charFun_le_one _
      have hre : a n j ≤ ‖charFun (P.map (ξ n j)) u‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      exact hre.trans hnorm
    have ha_pos : ∀ᶠ n in atTop, ∀ j : Fin (m n), 0 < a n j := by
      have hεlt : ∀ᶠ n in atTop, ε n < 1 :=
        hε.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hsmall, hεlt] with n hsm hlt j
      linarith [hsm j, ha_le n j]
    have hμ_eq (n : ℕ) :
        charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u = ((∏ j, a n j : ℝ) : ℂ) := by
      have hprod := charFun_eq_prod_of_hasLaw_sum (X := ξ n)
        (fun j => (hnull.measurable n j).aemeasurable) (hnull.iIndepFun_row n) (hμ n) u
      rw [hprod, show (∏ j, charFun (P.map (ξ n j)) u) = ∏ j, (a n j : ℂ) from
        Finset.prod_congr rfl fun j _ => ha_real n j, ← Complex.ofReal_prod]
    have hμ'_eq (n : ℕ) :
        charFun (μ' n : Measure (EuclideanSpace ℝ (Fin d))) u =
          ∏ j, Complex.exp (((a n j - 1 : ℝ) : ℂ)) := by
      have hprod := charFun_eq_prod_of_hasLaw_sum (X := ξ' n)
        (fun j => (hlaw n j).aemeasurable) (hindep n) (hμ' n) u
      rw [hprod]
      refine Finset.prod_congr rfl fun j _ => ?_
      haveI : IsProbabilityMeasure (P.map (ξ n j)) :=
        isProbabilityMeasure_map_of_aemeasurable (hnull.measurable n j).aemeasurable
      rw [(hlaw n j).map_eq, charFun_compoundPoisson_prob, ha_real n j]
      congr 1
      push_cast
      ring
    have hiff := tendsto_prod_iff_tendsto_prod_exp (m := m) a ha_pos ha_le ε hε hε0 hsmall k hk c
    rw [show (fun n => charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u) =
        fun n => ((∏ j, a (k n) j : ℝ) : ℂ) from funext fun n => hμ_eq (k n),
      show (fun n => charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u) =
        fun n => ∏ j, Complex.exp (((a (k n) j - 1 : ℝ) : ℂ)) from funext fun n => hμ'_eq (k n)]
    exact hiff
  intro k hk ρ
  rw [Kallenberg.weak_convergence_iff_charFun (μ ∘ k) ρ,
    Kallenberg.weak_convergence_iff_charFun (μ' ∘ k) ρ]
  exact forall_congr' fun u => key u k hk (charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) u)

/-! ### Tools for the i.i.d. case (7.2(iii)) -/

/-- A continuous logarithm on a ball which vanishes at the origin and satisfies `exp h = 1`
everywhere on the ball is identically zero. -/
private lemma eq_zero_of_continuousOn_exp_eq_one_on_ball
    {r : ℝ} (hr : 0 < r) {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ContinuousOn h (Metric.ball 0 r))
    (hexp : ∀ v ∈ Metric.ball 0 r, Complex.exp (h v) = 1)
    (hzero : h 0 = 0) :
    ∀ v ∈ Metric.ball 0 r, h v = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  have hUc : IsPreconnected U := Metric.isPreconnected_ball
  let A : Set (EuclideanSpace ℝ (Fin d)) := U ∩ {v | ‖h v‖ < 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := U ∩ {v | 1 < ‖h v‖}
  have hA : IsOpen A := hh.norm.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
  have hB : IsOpen B := hh.norm.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  have hcover : U ⊆ A ∪ B := by
    intro v hv
    by_cases hlt : ‖h v‖ < 1
    · exact Or.inl ⟨hv, hlt⟩
    · refine Or.inr ⟨hv, ?_⟩
      have hexp0 : Complex.exp (h v) = Complex.exp 0 := by simpa using hexp v hv
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
      rw [zero_add] at hk
      have hnorm : ‖h v‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk, show (k : ℂ) * (2 * (Real.pi : ℂ) * I) =
          ((k : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) by push_cast; ring]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      change 1 < ‖h v‖
      rw [hnorm] at hlt ⊢
      have hge : 1 ≤ |(k : ℝ)| * (2 * Real.pi) := le_of_not_gt hlt
      refine lt_of_le_of_ne hge ?_
      intro hEq
      by_cases hk0 : k = 0
      · rw [hk0] at hEq
        simp at hEq
      · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        nlinarith [Real.pi_gt_three]
  have hdisj : U ∩ (A ∩ B) = ∅ := by
    ext v
    constructor
    · intro hv
      have hlt : ‖h v‖ < 1 := hv.2.1.2
      have hgt : 1 < ‖h v‖ := hv.2.2.2
      linarith
    · intro hv
      exact absurd hv (by simp)
  have hsub := (isPreconnected_iff_subset_of_disjoint.mp hUc) A B hA hB hcover hdisj
  have hmem0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := Metric.mem_ball_self hr
  have hsubA : U ⊆ A := by
    rcases hsub with hA' | hB'
    · exact hA'
    · exfalso
      have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B := hB' hmem0
      have hgt : 1 < ‖h 0‖ := h0B.2
      simp [hzero] at hgt
      linarith
  intro v hv
  have hlt : ‖h v‖ < 1 := (hsubA hv).2
  have hexp0 : Complex.exp (h v) = Complex.exp 0 := by simpa using hexp v hv
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp0
  rw [zero_add] at hk
  have hnorm : ‖h v‖ = |(k : ℝ)| * (2 * Real.pi) := by
    rw [hk, show (k : ℂ) * (2 * (Real.pi : ℂ) * I) =
      ((k : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) by push_cast; ring]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hk0 : k = 0 := by
    have hlt' : |(k : ℝ)| * (2 * Real.pi) < 1 := by rwa [← hnorm]
    have hlt2 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hlt2)
  rw [hk, hk0]
  simp

/-- The elementary estimate `‖z^q - 1 - q(z - 1)‖ ≤ q(q-1)/2 ‖z - 1‖^2` for `|z| = 1`. -/
private theorem norm_pow_sub_one_sub_mul_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) {q : ℕ} (hq : 0 < q) :
    ‖z ^ q - 1 - (q : ℂ) * (z - 1)‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ ^ 2 := by
  have hgeom : ∀ j : ℕ, z ^ j - 1 = (z - 1) * ∑ i ∈ Finset.range j, z ^ i := by
    intro j
    rw [← geom_sum_mul, mul_comm]
  have hterm : ∀ j : ℕ, ‖z ^ j - 1‖ ≤ (j : ℝ) * ‖z - 1‖ := by
    intro j
    rw [hgeom j, norm_mul]
    calc
      ‖z - 1‖ * ‖∑ i ∈ Finset.range j, z ^ i‖ ≤ ‖z - 1‖ * ∑ i ∈ Finset.range j, ‖z ^ i‖ := by
        gcongr
        exact norm_sum_le _ _
      _ = ‖z - 1‖ * (j : ℝ) := by
        congr 1
        calc
          ∑ i ∈ Finset.range j, ‖z ^ i‖ = ∑ i ∈ Finset.range j, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_pow, hz, one_pow]
          _ = j := by simp
      _ = (j : ℝ) * ‖z - 1‖ := by ring
  have hsum : ∑ j ∈ Finset.range q, (z ^ j - 1) = (∑ j ∈ Finset.range q, z ^ j) - q := by
    rw [Finset.sum_sub_distrib]
    simp
  have hid : z ^ q - 1 - (q : ℂ) * (z - 1) = (z - 1) * ∑ j ∈ Finset.range q, (z ^ j - 1) := by
    rw [hsum, ← geom_sum_mul]
    ring
  rw [hid, norm_mul]
  have hsum_bound : ‖∑ j ∈ Finset.range q, (z ^ j - 1)‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ := by
    calc
      ‖∑ j ∈ Finset.range q, (z ^ j - 1)‖ ≤ ∑ j ∈ Finset.range q, ‖z ^ j - 1‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range q, (j : ℝ) * ‖z - 1‖ := by
        refine Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j ∈ Finset.range q, (j : ℝ)) * ‖z - 1‖ := by rw [Finset.sum_mul]
      _ = (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ := by
        have hq1 : 1 ≤ q := hq
        have h2 : (∑ j ∈ Finset.range q, (j : ℝ)) * 2 = (q : ℝ) * ((q : ℝ) - 1) := by
          have h := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two q)
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sum] at h
          simpa using h
        have hsum_id : (∑ j ∈ Finset.range q, (j : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
          linarith
        rw [hsum_id]
  calc
    ‖z - 1‖ * ‖∑ j ∈ Finset.range q, (z ^ j - 1)‖
        ≤ ‖z - 1‖ * ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖) := by
          gcongr
    _ = (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖z - 1‖ ^ 2 := by ring

/-- The integer-multiple inequality for characteristic functions of probability laws. -/
private theorem norm_charFun_smul_sub_one_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] (v : E) {q : ℕ} (hq : 0 < q) :
    ‖charFun μ ((q : ℝ) • v) - 1‖ ≤ (q : ℝ) ^ 2 * ‖charFun μ v - 1‖ := by
  let Z : E → ℂ := fun x => cexp (⟪x, v⟫ * I)
  have hZ_norm (x : E) : ‖Z x‖ = 1 := by simp [Z, Complex.norm_exp_ofReal_mul_I]
  have hZ_int : Integrable Z μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [hZ_norm x]
  have hZq_int : Integrable (fun x : E => (Z x) ^ q) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [norm_pow, hZ_norm x, one_pow]
  have hconst : Integrable (fun _ : E => (1 : ℂ)) μ := integrable_const _
  have hZminus : Integrable (fun x : E => Z x - 1) μ := hZ_int.sub hconst
  have hZq_char : ∫ x, (Z x) ^ q ∂μ = charFun μ ((q : ℝ) • v) := by
    have hpow : ∀ x : E, (Z x) ^ q = cexp (⟪x, (q : ℝ) • v⟫ * I) := by
      intro x
      change (cexp (⟪x, v⟫ * I)) ^ q = cexp (⟪x, (q : ℝ) • v⟫ * I)
      rw [← Complex.exp_nat_mul]
      congr 1
      rw [inner_smul_right]
      push_cast
      ring
    simp_rw [hpow]
    rw [charFun_apply]
  have hZ_char : ∫ x, Z x ∂μ = charFun μ v := by
    rw [charFun_apply]
  have hnorm_sq_pt (x : E) : ‖Z x - 1‖ ^ 2 = 2 * (1 - (Z x).re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
    have hZns : Complex.normSq (Z x) = 1 := by
      rw [← Complex.sq_norm, hZ_norm x]
      norm_num
    simp [hZns]
    ring
  have hnorm_sq_int : ∫ x, ‖Z x - 1‖ ^ 2 ∂μ = 2 * (1 - (charFun μ v).re) := by
    simp_rw [hnorm_sq_pt]
    rw [integral_const_mul]
    have hre_int : ∫ x, (Z x).re ∂μ = (charFun μ v).re := by
      have hcomm := integral_re hZ_int
      rw [hZ_char] at hcomm
      simpa [RCLike.re_eq_complex_re] using hcomm
    have hint_re : Integrable (fun x => (Z x).re) μ :=
      Complex.reCLM.integrable_comp hZ_int
    rw [integral_sub (integrable_const 1) hint_re]
    have hre_const : ∫ _x : E, (1 : ℝ) ∂μ = 1 := by
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one]
      simp
    rw [hre_const, hre_int]
  have hpoint : ∀ x : E, ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2 :=
    fun x => norm_pow_sub_one_sub_mul_sub_one_le (hZ_norm x) hq
  have hint_f : Integrable (fun x : E => (Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) μ := by
    refine Integrable.of_bound (by fun_prop) (2 + 2 * (q : ℝ)) (ae_of_all _ fun x => ?_)
    have h1 : ‖(Z x) ^ q - 1‖ ≤ 2 := by
      calc
        ‖(Z x) ^ q - 1‖ ≤ ‖(Z x) ^ q‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hZ_norm x, one_pow]; norm_num
    have h2 : ‖(q : ℂ) * (Z x - 1)‖ ≤ 2 * (q : ℝ) := by
      rw [norm_mul]
      have hqnorm : ‖(q : ℂ)‖ = (q : ℝ) := by
        rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg q)]
      rw [hqnorm]
      have hZn : ‖Z x - 1‖ ≤ 2 := by
        calc
          ‖Z x - 1‖ ≤ ‖Z x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hZ_norm x]; norm_num
      exact (mul_le_mul_of_nonneg_left hZn (show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q)).trans_eq
        (by ring)
    calc
      ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ≤ ‖(Z x) ^ q - 1‖ + ‖(q : ℂ) * (Z x - 1)‖ :=
        norm_sub_le _ _
      _ ≤ 2 + 2 * (q : ℝ) := by linarith
  have hint_norm : Integrable (fun x : E => ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖) μ :=
    hint_f.norm
  have hint_g : Integrable (fun x : E => (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) (2 * (q : ℝ) ^ 2) (ae_of_all _ fun x => ?_)
    have hZn : ‖Z x - 1‖ ≤ 2 := by
      calc
        ‖Z x - 1‖ ≤ ‖Z x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hZ_norm x]; norm_num
    have hsq : ‖Z x - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (Z x - 1)]
    have hq1 : 1 ≤ q := hq
    have hcoef : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) / 2 := by
      have : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        linarith
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoef (sq_nonneg _))]
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    calc
      (q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2
          ≤ (q : ℝ) * ((q : ℝ) - 1) / 2 * 4 := by
            gcongr
      _ = 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by ring
      _ ≤ 2 * (q : ℝ) ^ 2 := by nlinarith
  have hbound : ‖∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ‖ ≤
      (q : ℝ) * ((q : ℝ) - 1) * ‖charFun μ v - 1‖ := by
    have h1 := norm_integral_le_integral_norm (μ := μ) (fun x : E => (Z x) ^ q - 1 - (q : ℂ) * (Z x - 1))
    have h2 : ∫ x, ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ∂μ ≤
        ∫ x, ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) ∂μ :=
      integral_mono hint_norm hint_g (fun x => hpoint x)
    have h3 : ∫ x, ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) ∂μ =
        (q : ℝ) * ((q : ℝ) - 1) * (1 - (charFun μ v).re) := by
      rw [integral_const_mul, hnorm_sq_int]
      ring
    have h4 : (q : ℝ) * ((q : ℝ) - 1) * (1 - (charFun μ v).re) ≤
        (q : ℝ) * ((q : ℝ) - 1) * ‖charFun μ v - 1‖ := by
      have hq1 : 1 ≤ q := hq
      have hcoef : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        nlinarith
      gcongr
      calc
        1 - (charFun μ v).re = (1 - charFun μ v).re := by simp
        _ ≤ |(1 - charFun μ v).re| := le_abs_self _
        _ ≤ ‖1 - charFun μ v‖ := Complex.abs_re_le_norm _
        _ = ‖charFun μ v - 1‖ := norm_sub_rev _ _
    calc
      ‖∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ‖
          ≤ ∫ x, ‖(Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)‖ ∂μ := h1
      _ ≤ ∫ x, ((q : ℝ) * ((q : ℝ) - 1) / 2 * ‖Z x - 1‖ ^ 2) ∂μ := h2
      _ = (q : ℝ) * ((q : ℝ) - 1) * (1 - (charFun μ v).re) := h3
      _ ≤ (q : ℝ) * ((q : ℝ) - 1) * ‖charFun μ v - 1‖ := h4
  have hLHS : ∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ =
      charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1) := by
    have hint_q : Integrable (fun x : E => (q : ℂ) * (Z x - 1)) μ :=
      hZminus.const_mul (q : ℂ)
    calc
      ∫ x, ((Z x) ^ q - 1 - (q : ℂ) * (Z x - 1)) ∂μ =
          (∫ x, ((Z x) ^ q - 1) ∂μ) - ∫ x, (q : ℂ) * (Z x - 1) ∂μ :=
        integral_sub (hZq_int.sub hconst) hint_q
      _ = (∫ x, (Z x) ^ q ∂μ - ∫ x, (1 : ℂ) ∂μ) -
          (q : ℂ) * ∫ x, (Z x - 1) ∂μ := by
        have h1 : ∫ x, ((Z x) ^ q - 1) ∂μ = ∫ x, (Z x) ^ q ∂μ - ∫ x, (1 : ℂ) ∂μ :=
          integral_sub hZq_int hconst
        have h2 : ∫ x, (q : ℂ) * (Z x - 1) ∂μ = (q : ℂ) * ∫ x, (Z x - 1) ∂μ :=
          integral_const_mul _ _
        rw [h1, h2]
      _ = (charFun μ ((q : ℝ) • v) - 1) - (q : ℂ) * (charFun μ v - 1) := by
        have hint_one : ∫ x, (1 : ℂ) ∂μ = 1 := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one]
          simp
        have h3 : ∫ x, (Z x - 1) ∂μ = ∫ x, Z x ∂μ - ∫ x, (1 : ℂ) ∂μ :=
          integral_sub hZ_int hconst
        rw [hZq_char, hint_one, h3, hZ_char, hint_one]
      _ = charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1) := by ring
  have htriang : ‖charFun μ ((q : ℝ) • v) - 1‖ ≤
      ‖charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)‖ +
        (q : ℝ) * ‖charFun μ v - 1‖ := by
    have hsplit : charFun μ ((q : ℝ) • v) - 1 =
        (charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)) +
          (q : ℂ) * (charFun μ v - 1) := by ring
    conv_lhs => rw [hsplit]
    calc
      ‖(charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)) +
          (q : ℂ) * (charFun μ v - 1)‖
          ≤ ‖charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)‖ +
            ‖(q : ℂ) * (charFun μ v - 1)‖ := norm_add_le _ _
      _ = ‖charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)‖ +
          (q : ℝ) * ‖charFun μ v - 1‖ := by
        congr 1
        rw [norm_mul]
        have hqnorm : ‖(q : ℂ)‖ = (q : ℝ) := by
          rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg q)]
        rw [hqnorm]
  calc
    ‖charFun μ ((q : ℝ) • v) - 1‖
        ≤ ‖charFun μ ((q : ℝ) • v) - 1 - (q : ℂ) * (charFun μ v - 1)‖ +
            (q : ℝ) * ‖charFun μ v - 1‖ := htriang
    _ ≤ (q : ℝ) * ((q : ℝ) - 1) * ‖charFun μ v - 1‖ + (q : ℝ) * ‖charFun μ v - 1‖ := by
      gcongr
      rw [← hLHS]
      exact hbound
    _ = (q : ℝ) ^ 2 * ‖charFun μ v - 1‖ := by ring

/-- The characteristic function at zero of a probability law is one. -/
private theorem charFun_zero_prob {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] : charFun μ 0 = 1 := by
  rw [charFun_zero, measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

/-- For an i.i.d. row, the characteristic function of the row sum is the `m n`-th power of the
one-term characteristic function. -/
private theorem iid_row_sum_charFun_eq_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hiid : IsIIDArray ξ P) {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ n, HasLaw (fun ω => ∑ j, ξ n j ω) (μ n) P)
    (n : ℕ) (j₀ : Fin (m n)) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
      (charFun (P.map (ξ n j₀)) u) ^ (m n) := by
  have hprod := charFun_eq_prod_of_hasLaw_sum (X := ξ n)
    (fun j => (hiid.measurable n j).aemeasurable) (hiid.iIndepFun_row n) (hμ n) u
  rw [hprod]
  have hterm : ∀ j : Fin (m n), charFun (P.map (ξ n j)) u =
      charFun (P.map (ξ n j₀)) u := by
    intro j
    rw [(hiid.identDistrib n j j₀).map_eq]
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For an i.i.d. row, the characteristic function of the sum of the associated compound Poisson
variables is the exponential of `m n (phi - 1)`. -/
private theorem iid_row_sum_compoundPoisson_charFun_eq_exp
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    (hiid : IsIIDArray ξ P) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    {μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ' : ∀ n, HasLaw (fun ω => ∑ j, ξ' n j ω) (μ' n) P')
    (n : ℕ) (j₀ : Fin (m n)) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (μ' n : Measure (EuclideanSpace ℝ (Fin d))) u =
      cexp ((m n : ℂ) * (charFun (P.map (ξ n j₀)) u - 1)) := by
  have hprod := charFun_eq_prod_of_hasLaw_sum (X := ξ' n)
    (fun j => (hlaw n j).aemeasurable) (hindep n) (hμ' n) u
  rw [hprod]
  have hterm : ∀ j : Fin (m n), charFun (P'.map (ξ' n j)) u =
      cexp (charFun (P.map (ξ n j₀)) u - 1) := by
    intro j
    haveI : IsProbabilityMeasure (P.map (ξ n j)) :=
      isProbabilityMeasure_map_of_aemeasurable (hiid.measurable n j).aemeasurable
    rw [(hlaw n j).map_eq, charFun_compoundPoisson_prob]
    rw [(hiid.identDistrib n j j₀).map_eq]
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]

/-- Small-ball bound for the one-term characteristic functions of an i.i.d. row along a subsequence
on which either the row sums or their compound Poisson counterparts converge weakly. -/
private theorem iid_charFun_smallBall_bound
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hiid : IsIIDArray ξ P) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω => ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω => ∑ j, ξ' n j ω) (μ' n) P')
    (k : ℕ → ℕ) (hk : StrictMono k)
    (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hconv : Tendsto (fun n => μ (k n)) atTop (𝓝 ρ) ∨
             Tendsto (fun n => μ' (k n)) atTop (𝓝 ρ)) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j : Fin (m (k n)),
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < r →
        (m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j)) v - 1‖ ≤ C := by
  classical
  have hm_pos : ∀ᶠ n in atTop, 0 < m (k n) := by
    have hm_top : Tendsto (fun n => m (k n)) atTop atTop :=
      hiid.tendsto_length.comp hk.tendsto_atTop
    exact hm_top.eventually (Ioi_mem_atTop 0)
  have hcharρ_cont : ContinuousAt (fun v : EuclideanSpace ℝ (Fin d) =>
      charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v) 0 :=
    continuous_charFun.continuousAt
  obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hcharρ_cont (1 / 4) (by norm_num)
  have hr0 : 0 < δ / 2 := by positivity
  have hρ_small : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ δ / 2 →
      ‖charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ < 1 / 4 := by
    intro v hv
    have h := hδball (x := v) (by rw [dist_zero_right]; linarith)
    rw [dist_eq_norm', charFun_zero_prob, norm_sub_rev] at h
    exact h
  have small_of_converges (ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (hν : Tendsto (fun n => ν (k n)) atTop (𝓝 ρ)) :
      ∀ᶠ n in atTop, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2),
        ‖charFun (ν (k n) : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ < 1 / 2 := by
    have hunif := (Metric.tendstoUniformlyOn_iff.mp
      (Kallenberg.uniformOn_charFun_of_weak_convergence (ν ∘ k) ρ hν
        (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2))
        Metric.isBounded_closedBall)) (1 / 4) (by norm_num)
    filter_upwards [hunif] with n hn v hv
    have h1 : dist (charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v)
        (charFun (ν (k n) : Measure (EuclideanSpace ℝ (Fin d))) v) < 1 / 4 := hn v hv
    rw [dist_eq_norm'] at h1
    have h2 : ‖charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ < 1 / 4 := by
      refine hρ_small v ?_
      have := Metric.mem_closedBall.mp hv
      rwa [dist_zero_right] at this
    have hsplit : charFun (ν (k n) : Measure (EuclideanSpace ℝ (Fin d))) v - 1 =
        (charFun (ν (k n) : Measure (EuclideanSpace ℝ (Fin d))) v -
          charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v) +
          (charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v - 1) := by ring
    calc
      ‖charFun (ν (k n) : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖
          ≤ ‖charFun (ν (k n) : Measure (EuclideanSpace ℝ (Fin d))) v -
              charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v‖ +
            ‖charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ := by
            rw [hsplit]
            exact norm_add_le _ _
      _ < 1 / 4 + 1 / 4 := by
            have h3 : ‖charFun (ν (k n) : Measure (EuclideanSpace ℝ (Fin d))) v -
                charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) v‖ < 1 / 4 := h1
            linarith
      _ = 1 / 2 := by norm_num
  rcases hconv with hconvμ | hconvμ'
  · -- Case where the original row sums converge.
    have hsmall := small_of_converges μ hconvμ
    refine ⟨δ / 2 / 2, by positivity, 3 / 2, by norm_num, ?_⟩
    filter_upwards [hsmall, hm_pos] with n hsm hpos j v hv
    let j0 : Fin (m (k n)) := ⟨0, hpos⟩
    let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)
    have hsm_closed : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2),
        ‖charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ < 1 / 2 := hsm
    have hphi_ne : ∀ w ∈ U, charFun (P.map (ξ (k n) j0)) w ≠ 0 := by
      intro w hw hzero
      have hsm_w := hsm_closed w (by

        rw [Metric.mem_closedBall, dist_zero_right]

        have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) := hw

        have hwlt : ‖w‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw'

        linarith [hwlt])
      have hw_eq : charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w = 0 := by
        rw [iid_row_sum_charFun_eq_pow hiid hμ (k n) j0 w, hzero,
          zero_pow (Nat.ne_of_gt hpos)]
      rw [hw_eq] at hsm_w
      norm_num at hsm_w
    have hU_simply : IsSimplyConnected U := by
      haveI : ContractibleSpace U := Metric.contractibleSpace_ball hr0
      change SimplyConnectedSpace U
      infer_instance
    have hphi_cont : ContinuousOn (fun w => charFun (P.map (ξ (k n) j0)) w) U :=
      continuous_charFun.continuousOn
    have hphi_not_mem : (0 : ℂ) ∉ (fun w => charFun (P.map (ξ (k n) j0)) w) '' U := by
      rintro ⟨w, hw, hw0⟩
      exact hphi_ne w hw (by simpa using hw0)
    obtain ⟨ℓ, hℓ_cont, hℓ_exp⟩ :=
      Complex.exists_continuousOn_eqOn_exp_comp hU_simply Metric.isOpen_ball hphi_cont hphi_not_mem
    let ℓ' : EuclideanSpace ℝ (Fin d) → ℂ := fun w => ℓ w - ℓ 0
    have hℓ'_cont : ContinuousOn ℓ' U := hℓ_cont.sub continuousOn_const
    have hℓ0 : cexp (ℓ 0) = 1 := by
      have h : cexp (ℓ 0) = charFun (P.map (ξ (k n) j0)) 0 := by
        simpa using hℓ_exp (Metric.mem_ball_self hr0)
      rw [h]
      haveI : IsProbabilityMeasure (P.map (ξ (k n) j0)) :=
        isProbabilityMeasure_map_of_aemeasurable (hiid.measurable (k n) j0).aemeasurable
      exact charFun_zero_prob
    have hℓ'_exp : ∀ w ∈ U, cexp (ℓ' w) = charFun (P.map (ξ (k n) j0)) w := by
      intro w hw
      have h : cexp (ℓ w) = charFun (P.map (ξ (k n) j0)) w := by
        simpa using hℓ_exp hw
      change cexp (ℓ w - ℓ 0) = _
      rw [Complex.exp_sub, h, hℓ0, div_one]
    have hℓ'_zero : ℓ' 0 = 0 := by simp [ℓ']
    let L : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
      Complex.log (charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w)
    have h_slit : ∀ w ∈ U, charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w ∈
        Complex.slitPlane := by
      intro w hw
      have hsm_w := hsm_closed w (by

        rw [Metric.mem_closedBall, dist_zero_right]

        have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) := hw

        have hwlt : ‖w‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw'

        linarith [hwlt])
      rw [Complex.mem_slitPlane_iff]
      left
      have hco : (charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re =
          1 - (1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re := by simp
      have h2 : -(1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re ≤
          |(1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re| := neg_le_abs _
      have h3 : |(1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re| ≤
          ‖1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w‖ :=
        Complex.abs_re_le_norm _
      have h4 : ‖1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w‖ =
          ‖charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ := norm_sub_rev _ _
      have h5 : (1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re ≤
          ‖charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ := by
        calc
          (1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re
              ≤ |(1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re| := le_abs_self _
          _ ≤ ‖1 - charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w‖ := Complex.abs_re_le_norm _
          _ = ‖charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ := norm_sub_rev _ _
      linarith [hco, h5, hsm_w]
    have hL_cont : ContinuousOn L U :=
      (continuous_charFun (μ := (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))))).continuousOn.clog
        h_slit
    have hL_zero : L 0 = 0 := by
      change Complex.log (charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) 0) = 0
      haveI : IsProbabilityMeasure (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
      rw [charFun_zero_prob, Complex.log_one]
    have hL_bound : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2 / 2),
        ‖L w‖ ≤ 3 / 4 := by
      intro w hw
      have hwvec : ‖w‖ ≤ δ / 2 / 2 := by
        have := Metric.mem_closedBall.mp hw
        rwa [dist_zero_right] at this
      have hsm_w : ‖charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ < 1 / 2 := by
        refine hsm_closed w ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      let z : ℂ := charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1
      have hz : ‖z‖ < 1 / 2 := hsm_w
      have hlog := Complex.norm_log_one_add_sub_self_le (z := z) (by linarith)
      have hz1 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
      have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z‖) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hbound : ‖Complex.log (1 + z) - z‖ ≤ 1 / 4 := by
        calc
          ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hlog
          _ ≤ (1 / 4) * 2 / 2 := by
            have hprod := mul_le_mul hz1 hinv (inv_nonneg.mpr (by linarith)) (by norm_num : (0:ℝ) ≤ 1/4)
            linarith
          _ = 1 / 4 := by norm_num
      have hrew : Complex.log (charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w) =
          Complex.log (1 + z) := by
        congr 1
        simp [z]
      rw [show L w = Complex.log (charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w) from rfl,
        hrew]
      calc
        ‖Complex.log (1 + z)‖ = ‖(Complex.log (1 + z) - z) + z‖ := by ring_nf
        _ ≤ ‖Complex.log (1 + z) - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 / 2 := by linarith
        _ = 3 / 4 := by norm_num
    let hfn : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
      (m (k n) : ℂ) * ℓ' w - L w
    have hh_cont : ContinuousOn hfn U := (continuousOn_const.mul hℓ'_cont).sub hL_cont
    have hh_zero : hfn 0 = 0 := by simp [hfn, hℓ'_zero, hL_zero]
    have hh_exp : ∀ w ∈ U, Complex.exp (hfn w) = 1 := by
      intro w hw
      have hne : charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w ≠ 0 := by
        intro h0
        have hsm_w := hsm_closed w (by

          rw [Metric.mem_closedBall, dist_zero_right]

          have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) := hw

          have hwlt : ‖w‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw'

          linarith [hwlt])
        rw [h0] at hsm_w
        norm_num at hsm_w
      have hℓn_exp : Complex.exp ((m (k n) : ℂ) * ℓ' w) =
          charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w := by
        rw [Complex.exp_nat_mul, hℓ'_exp w hw,
          ← iid_row_sum_charFun_eq_pow hiid hμ (k n) j0 w]
      have hL_exp : Complex.exp (L w) =
          charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w := by
        change Complex.exp (Complex.log (charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) w)) = _
        exact Complex.exp_log hne
      rw [show hfn w = (m (k n) : ℂ) * ℓ' w - L w from rfl, Complex.exp_sub, hℓn_exp, hL_exp]
      exact div_self hne
    have hh_eq : ∀ w ∈ U, hfn w = 0 :=
      eq_zero_of_continuousOn_exp_eq_one_on_ball hr0 hh_cont hh_exp hh_zero
    have hvU : v ∈ U := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hδ]
    have hv_closed : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hv
    have hnorm_rel : (m (k n) : ℂ) * ℓ' v = L v := by
      have := hh_eq v hvU
      exact sub_eq_zero.mp (by simpa [hfn] using this)
    have hmul : (m (k n) : ℝ) * ‖ℓ' v‖ ≤ 3 / 4 := by
      have h1 : ‖(m (k n) : ℂ) * ℓ' v‖ = ‖L v‖ := by rw [hnorm_rel]
      rw [norm_mul] at h1
      have hmnorm : ‖(m (k n) : ℂ)‖ = (m (k n) : ℝ) := by
        rw [show (m (k n) : ℂ) = ((m (k n) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [hmnorm] at h1
      rw [h1]
      exact hL_bound v hv_closed
    have hm_ge_one : (1 : ℝ) ≤ (m (k n) : ℝ) := by
      have : (1 : ℕ) ≤ m (k n) := hpos
      exact_mod_cast this
    have hℓ_le_one : ‖ℓ' v‖ ≤ 1 := by
      have hposc : (0 : ℝ) < (m (k n) : ℝ) := by exact_mod_cast hpos
      have : ‖ℓ' v‖ ≤ (3 / 4) / (m (k n) : ℝ) := by
        rw [le_div_iff₀ hposc]
        simpa [mul_comm] using hmul
      have : (3 / 4) / (m (k n) : ℝ) ≤ 3 / 4 := by
        rw [div_le_iff₀ hposc]
        nlinarith
      linarith
    have hnorm : ‖charFun (P.map (ξ (k n) j0)) v - 1‖ = ‖cexp (ℓ' v) - 1‖ := by
      rw [← hℓ'_exp v hvU]
    have hmain : (m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j0)) v - 1‖ ≤ 3 / 2 := by
      rw [hnorm]
      have hexp_le := Complex.norm_exp_sub_one_le hℓ_le_one
      have hposc : (0 : ℝ) ≤ (m (k n) : ℝ) := Nat.cast_nonneg _
      calc
        (m (k n) : ℝ) * ‖cexp (ℓ' v) - 1‖ ≤ (m (k n) : ℝ) * (2 * ‖ℓ' v‖) := by gcongr
        _ = 2 * ((m (k n) : ℝ) * ‖ℓ' v‖) := by ring
        _ ≤ 2 * (3 / 4) := by linarith
        _ = 3 / 2 := by norm_num
    have hj_eq : charFun (P.map (ξ (k n) j)) v = charFun (P.map (ξ (k n) j0)) v := by
      rw [(hiid.identDistrib (k n) j j0).map_eq]
    simpa [hj_eq] using hmain
  · -- Case where the compound Poisson row sums converge.
    have hsmall := small_of_converges μ' hconvμ'
    refine ⟨δ / 2 / 2, by positivity, 3 / 4, by norm_num, ?_⟩
    filter_upwards [hsmall, hm_pos] with n hsm hpos j v hv
    let j0 : Fin (m (k n)) := ⟨0, hpos⟩
    let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)
    have hsm_closed : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2),
        ‖charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ < 1 / 2 := hsm
    let g : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
      (m (k n) : ℂ) * (charFun (P.map (ξ (k n) j0)) w - 1)
    have hg_cont : ContinuousOn g U :=
      continuousOn_const.mul ((continuous_charFun).continuousOn.sub continuousOn_const)
    have hg_zero : g 0 = 0 := by
      simp [g, charFun_zero, measureReal_def]
    let L : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
      Complex.log (charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w)
    have h_slit : ∀ w ∈ U, charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w ∈
        Complex.slitPlane := by
      intro w hw
      have hsm_w := hsm_closed w (by

        rw [Metric.mem_closedBall, dist_zero_right]

        have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) := hw

        have hwlt : ‖w‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw'

        linarith [hwlt])
      rw [Complex.mem_slitPlane_iff]
      left
      have hco : (charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re =
          1 - (1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re := by simp
      have h2 : -(1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re ≤
          |(1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re| := neg_le_abs _
      have h3 : |(1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re| ≤
          ‖1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w‖ :=
        Complex.abs_re_le_norm _
      have h4 : ‖1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w‖ =
          ‖charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ := norm_sub_rev _ _
      have h5 : (1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re ≤
          ‖charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ := by
        calc
          (1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re
              ≤ |(1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w).re| := le_abs_self _
          _ ≤ ‖1 - charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w‖ := Complex.abs_re_le_norm _
          _ = ‖charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ := norm_sub_rev _ _
      linarith [hco, h5, hsm_w]
    have hL_cont : ContinuousOn L U :=
      (continuous_charFun (μ := (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))))).continuousOn.clog
        h_slit
    have hL_zero : L 0 = 0 := by
      change Complex.log (charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) 0) = 0
      haveI : IsProbabilityMeasure (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) := inferInstance
      rw [charFun_zero_prob, Complex.log_one]
    have hL_bound : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2 / 2),
        ‖L w‖ ≤ 3 / 4 := by
      intro w hw
      have hwvec : ‖w‖ ≤ δ / 2 / 2 := by
        have := Metric.mem_closedBall.mp hw
        rwa [dist_zero_right] at this
      have hsm_w : ‖charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1‖ < 1 / 2 := by
        refine hsm_closed w ?_
        rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      let z : ℂ := charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w - 1
      have hz : ‖z‖ < 1 / 2 := hsm_w
      have hlog := Complex.norm_log_one_add_sub_self_le (z := z) (by linarith)
      have hz1 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
      have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z‖) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hbound : ‖Complex.log (1 + z) - z‖ ≤ 1 / 4 := by
        calc
          ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hlog
          _ ≤ (1 / 4) * 2 / 2 := by
            have hprod := mul_le_mul hz1 hinv (inv_nonneg.mpr (by linarith)) (by norm_num : (0:ℝ) ≤ 1/4)
            linarith
          _ = 1 / 4 := by norm_num
      have hrew : Complex.log (charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w) =
          Complex.log (1 + z) := by
        congr 1
        simp [z]
      rw [show L w = Complex.log (charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w) from rfl,
        hrew]
      calc
        ‖Complex.log (1 + z)‖ = ‖(Complex.log (1 + z) - z) + z‖ := by ring_nf
        _ ≤ ‖Complex.log (1 + z) - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 / 2 := by linarith
        _ = 3 / 4 := by norm_num
    have hh_cont : ContinuousOn (fun w => g w - L w) U := hg_cont.sub hL_cont
    have hh_zero : g 0 - L 0 = 0 := by rw [hg_zero, hL_zero, sub_self]
    have hh_exp : ∀ w ∈ U, Complex.exp (g w - L w) = 1 := by
      intro w hw
      have hne : charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w ≠ 0 := by
        intro h0
        have hsm_w := hsm_closed w (by

          rw [Metric.mem_closedBall, dist_zero_right]

          have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) := hw

          have hwlt : ‖w‖ < δ / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw'

          linarith [hwlt])
        rw [h0] at hsm_w
        norm_num at hsm_w
      have hg_exp : Complex.exp (g w) =
          charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w := by
        rw [show g w = (m (k n) : ℂ) * (charFun (P.map (ξ (k n) j0)) w - 1) from rfl,
          iid_row_sum_compoundPoisson_charFun_eq_exp hiid hindep hlaw hμ' (k n) j0 w]
      have hL_exp : Complex.exp (L w) =
          charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w := by
        change Complex.exp (Complex.log (charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) w)) = _
        exact Complex.exp_log hne
      rw [Complex.exp_sub, hg_exp, hL_exp]
      exact div_self hne
    have hh_eq : ∀ w ∈ U, g w - L w = 0 :=
      eq_zero_of_continuousOn_exp_eq_one_on_ball hr0 hh_cont hh_exp hh_zero
    have hvU : v ∈ U := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hδ]
    have hv_closed : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (δ / 2 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt hv
    have hg_eq : g v = L v := by
      have := hh_eq v hvU
      exact sub_eq_zero.mp this
    have hmain : (m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j0)) v - 1‖ ≤ 3 / 4 := by
      have hnorm : ‖g v‖ = (m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j0)) v - 1‖ := by
        rw [show g v = (m (k n) : ℂ) * (charFun (P.map (ξ (k n) j0)) v - 1) from rfl, norm_mul]
        congr 1
        rw [show (m (k n) : ℂ) = ((m (k n) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [← hnorm, hg_eq]
      exact hL_bound v hv_closed
    have hj_eq : charFun (P.map (ξ (k n) j)) v = charFun (P.map (ξ (k n) j0)) v := by
      rw [(hiid.identDistrib (k n) j j0).map_eq]
    simpa [hj_eq] using hmain

/-- Extension of the small-ball bound to all frequencies by the integer-multiple inequality. -/
private theorem iid_bound_all_u
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hiid : IsIIDArray ξ P) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω => ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω => ∑ j, ξ' n j ω) (μ' n) P')
    (k : ℕ → ℕ) (hk : StrictMono k)
    (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hconv : Tendsto (fun n => μ (k n)) atTop (𝓝 ρ) ∨
             Tendsto (fun n => μ' (k n)) atTop (𝓝 ρ))
    (u : EuclideanSpace ℝ (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j : Fin (m (k n)),
      (m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j)) u - 1‖ ≤ C := by
  obtain ⟨r, hr, C, hC0, hbdd⟩ :=
    iid_charFun_smallBall_bound hiid hindep hlaw hμ hμ' k hk ρ hconv
  obtain ⟨q, hqpos, hq⟩ : ∃ q : ℕ, 0 < q ∧ ‖u‖ < (q : ℝ) * r := by
    obtain ⟨q, hq⟩ := exists_nat_gt (‖u‖ / r)
    refine ⟨q + 1, Nat.succ_pos q, ?_⟩
    have hq' : ‖u‖ / r < (q : ℝ) + 1 := by
      calc
        ‖u‖ / r < (q : ℝ) := hq
        _ < (q : ℝ) + 1 := by linarith
    have : ‖u‖ < ((q : ℝ) + 1) * r := by
      have h := (div_lt_iff₀ hr).mp hq'
      simpa [Nat.cast_add, Nat.cast_one] using h
    simpa [Nat.cast_add, Nat.cast_one] using this
  let v : EuclideanSpace ℝ (Fin d) := ((q : ℝ)⁻¹) • u
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hv_norm : ‖v‖ < r := by
    have hv : ‖v‖ = (q : ℝ)⁻¹ * ‖u‖ := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)]
    rw [hv, inv_mul_lt_iff₀ hqposR]
    exact hq
  have hqv : (q : ℝ) • v = u := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hqposR.ne', one_smul]
  refine ⟨(q : ℝ) ^ 2 * C, by positivity, ?_⟩
  filter_upwards [hbdd] with n hn j
  haveI : IsProbabilityMeasure (P.map (ξ (k n) j)) :=
    isProbabilityMeasure_map_of_aemeasurable (hiid.measurable (k n) j).aemeasurable
  have h1 := norm_charFun_smul_sub_one_le (μ := P.map (ξ (k n) j)) v hqpos
  rw [← hqv]
  calc
    (m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j)) ((q : ℝ) • v) - 1‖
        ≤ (m (k n) : ℝ) * ((q : ℝ) ^ 2 * ‖charFun (P.map (ξ (k n) j)) v - 1‖) := by
          gcongr
    _ = (q : ℝ) ^ 2 * ((m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j)) v - 1‖) := by ring
    _ ≤ (q : ℝ) ^ 2 * C := by
          gcongr
          exact hn j v hv_norm

/-- The row-sum characteristic function and its compound Poisson counterpart differ by a quantity
tending to zero, once the one-term characteristic functions satisfy the uniform bound. -/
private theorem iid_charFun_sub_tendsto_zero
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hiid : IsIIDArray ξ P) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω => ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω => ∑ j, ξ' n j ω) (μ' n) P')
    (k : ℕ → ℕ) (hk : StrictMono k)
    (hbdd : ∀ u : EuclideanSpace ℝ (Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ j : Fin (m (k n)), (m (k n) : ℝ) * ‖charFun (P.map (ξ (k n) j)) u - 1‖ ≤ C)
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u -
      charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC0, hC⟩ := hbdd u
  let z : ℕ → ℂ := fun n =>
    if h : 0 < m (k n) then charFun (P.map (ξ (k n) ⟨0, h⟩)) u - 1 else 0
  have hm_pos : ∀ᶠ n in atTop, 0 < m (k n) := by
    have hm_top : Tendsto (fun n => m (k n)) atTop atTop :=
      hiid.tendsto_length.comp hk.tendsto_atTop
    exact hm_top.eventually (Ioi_mem_atTop 0)
  have hm_real_top : Tendsto (fun n => (m (k n) : ℝ)) atTop atTop := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (hiid.tendsto_length.comp hk.tendsto_atTop)
    simpa [Function.comp_def] using this
  have hzb : ∀ᶠ n in atTop, (m (k n) : ℝ) * ‖z n‖ ≤ C := by
    filter_upwards [hC, hm_pos] with n hn hpos
    have hz_eq : z n = charFun (P.map (ξ (k n) ⟨0, hpos⟩)) u - 1 := by simp [z, hpos]
    rw [hz_eq]
    exact hn ⟨0, hpos⟩
  have hzinv : Tendsto (fun n => C / (m (k n) : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => ((m (k n) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hm_real_top
    simpa [div_eq_mul_inv] using hinv.const_mul C
  have hz_norm_zero : Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzinv
      (Eventually.of_forall fun n => norm_nonneg _) ?_
    filter_upwards [hzb, hm_pos] with n hn hpos
    have hmposr : (0 : ℝ) < (m (k n) : ℝ) := by exact_mod_cast hpos
    exact (le_div_iff₀ hmposr).mpr (by simpa [mul_comm] using hn)
  have hz_small : ∀ᶠ n in atTop, ‖z n‖ ≤ 1 / 2 := by
    filter_upwards [hz_norm_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn
    exact le_of_lt hn
  have hzmul_sq_zero : Tendsto (fun n => (m (k n) : ℝ) * ‖z n‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => C * ‖z n‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul hz_norm_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hupper (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [hzb] with n hn
    have := mul_le_mul_of_nonneg_right hn (norm_nonneg (z n))
    nlinarith [norm_nonneg (z n)]
  let w : ℕ → ℂ := fun n => (m (k n) : ℂ) * Complex.log (1 + z n)
  let w' : ℕ → ℂ := fun n => (m (k n) : ℂ) * z n
  have hw'_bound : ∀ᶠ n in atTop, ‖w' n‖ ≤ C := by
    filter_upwards [hzb] with n hn
    rw [show w' n = (m (k n) : ℂ) * z n from rfl, norm_mul]
    have hmnorm : ‖(m (k n) : ℂ)‖ = (m (k n) : ℝ) := by
      rw [show (m (k n) : ℂ) = ((m (k n) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hmnorm]
    exact hn
  have hw_diff_zero : Tendsto (fun n => ‖w n - w' n‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzmul_sq_zero
      (Eventually.of_forall fun n => norm_nonneg _) ?_
    filter_upwards [hz_small] with n hn
    have hzlt : ‖z n‖ < 1 := by linarith
    have hw_exp : w n - w' n = (m (k n) : ℂ) * (Complex.log (1 + z n) - z n) := by
      simp [w, w', mul_sub]
    rw [hw_exp, norm_mul]
    have hmnorm : ‖(m (k n) : ℂ)‖ = (m (k n) : ℝ) := by
      rw [show (m (k n) : ℂ) = ((m (k n) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hmnorm]
    have hlog := Complex.norm_log_one_add_sub_self_le (z := z n) hzlt
    have hinv : (1 - ‖z n‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖z n‖) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hprod : ‖z n‖ ^ 2 * (1 - ‖z n‖)⁻¹ / 2 ≤ ‖z n‖ ^ 2 := by
      have h1 := mul_le_mul (le_refl (‖z n‖ ^ 2)) hinv
        (inv_nonneg.mpr (by linarith)) (sq_nonneg _)
      linarith
    have hcalc : ‖Complex.log (1 + z n) - z n‖ ≤ ‖z n‖ ^ 2 := hlog.trans hprod
    have hr := mul_le_mul_of_nonneg_left hcalc (Nat.cast_nonneg (m (k n)))
    simpa [mul_assoc] using hr
  have hμ_eq : ∀ᶠ n in atTop,
      charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (w n) := by
    filter_upwards [hm_pos, hz_small] with n hpos hsm
    have hz_eq : z n = charFun (P.map (ξ (k n) ⟨0, hpos⟩)) u - 1 := by simp [z, hpos]
    have hphi1 : charFun (P.map (ξ (k n) ⟨0, hpos⟩)) u = 1 + z n := by
      rw [hz_eq]
      ring
    have hne : 1 + z n ≠ 0 := by
      intro h0
      have hz1 : z n = -1 := by linear_combination h0
      rw [hz1] at hsm
      norm_num at hsm
    rw [iid_row_sum_charFun_eq_pow hiid hμ (k n) ⟨0, hpos⟩ u, hphi1]
    change (1 + z n) ^ (m (k n)) = cexp (w n)
    rw [show w n = (m (k n) : ℂ) * Complex.log (1 + z n) from rfl]
    conv_lhs => rw [← Complex.exp_log hne]
    rw [← Complex.exp_nat_mul]
  have hμ'_eq : ∀ᶠ n in atTop,
      charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u = cexp (w' n) := by
    filter_upwards [hm_pos] with n hpos
    have hz_eq : z n = charFun (P.map (ξ (k n) ⟨0, hpos⟩)) u - 1 := by simp [z, hpos]
    have h := iid_row_sum_compoundPoisson_charFun_eq_exp hiid hindep hlaw hμ' (k n) ⟨0, hpos⟩ u
    rw [h, ← hz_eq]
  have hsmall_diff : ∀ᶠ n in atTop, ‖w n - w' n‖ ≤ 1 := by
    filter_upwards [hw_diff_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    exact le_of_lt hn
  have hexp_bound : ∀ᶠ n in atTop, ‖cexp (w' n)‖ ≤ Real.exp C := by
    filter_upwards [hw'_bound] with n hn
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (le_trans (Complex.re_le_norm _) hn)
  have hexp_diff_zero : Tendsto (fun n => ‖cexp (w n) - cexp (w' n)‖) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => 2 * Real.exp C * ‖w n - w' n‖) atTop (𝓝 0) := by
      simpa using hw_diff_zero.const_mul (2 * Real.exp C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun n => norm_nonneg _) ?_
    filter_upwards [hexp_bound, hsmall_diff] with n hb hs
    have h1 : cexp (w n) - cexp (w' n) = cexp (w' n) * (cexp (w n - w' n) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1
      ring_nf
    rw [h1, norm_mul]
    have h2 := Complex.norm_exp_sub_one_le (x := w n - w' n) hs
    calc
      ‖cexp (w' n)‖ * ‖cexp (w n - w' n) - 1‖ ≤ Real.exp C * (2 * ‖w n - w' n‖) := by
        gcongr
      _ = 2 * Real.exp C * ‖w n - w' n‖ := by ring_nf
  have hnorm_zero : Tendsto (fun n =>
      ‖charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u -
        charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u‖) atTop (𝓝 0) := by
    refine hexp_diff_zero.congr' ?_
    filter_upwards [hμ_eq, hμ'_eq] with n h1 h2
    rw [h1, h2]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero

/-- [kallenberg2021], Proposition 7.2(iii): the same for an i.i.d. array. -/
theorem subseqEquiv_compoundPoisson_of_iid
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → Fin (m n) → Ω' → EuclideanSpace ℝ (Fin d)}
    {μ μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hiid : IsIIDArray ξ P)
    (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P')
    (hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ n j ω) (μ n) P)
    (hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, ξ' n j ω) (μ' n) P') :
    SubseqEquiv μ μ' := by
  intro k hk ρ
  constructor
  · intro hμk
    have hbdd := fun u => iid_bound_all_u hiid hindep hlaw hμ hμ' k hk ρ (Or.inl hμk) u
    rw [Kallenberg.weak_convergence_iff_charFun (μ ∘ k) ρ] at hμk
    rw [Kallenberg.weak_convergence_iff_charFun (μ' ∘ k) ρ]
    intro u
    have hdiff := iid_charFun_sub_tendsto_zero hiid hindep hlaw hμ hμ' k hk hbdd u
    have hlim : Tendsto (fun n => charFun (μ' (k n) : Measure (EuclideanSpace ℝ (Fin d))) u)
        atTop (𝓝 (charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
      have h := (hμk u).sub hdiff
      simpa [sub_sub_cancel] using h
    exact hlim
  · intro hμ'k
    have hbdd := fun u => iid_bound_all_u hiid hindep hlaw hμ hμ' k hk ρ (Or.inr hμ'k) u
    rw [Kallenberg.weak_convergence_iff_charFun (μ' ∘ k) ρ] at hμ'k
    rw [Kallenberg.weak_convergence_iff_charFun (μ ∘ k) ρ]
    intro u
    have hdiff := iid_charFun_sub_tendsto_zero hiid hindep hlaw hμ hμ' k hk hbdd u
    have hlim : Tendsto (fun n => charFun (μ (k n) : Measure (EuclideanSpace ℝ (Fin d))) u)
        atTop (𝓝 (charFun (ρ : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
      have h := hdiff.add (hμ'k u)
      simpa using h
    exact hlim

/-! ### Corollary 7.4 -/

/-- A complex number within distance `1/2` of `1` lies in the slit plane. -/
private theorem mem_slitPlane_of_norm_sub_one_lt_half {z : ℂ} (hz : ‖z - 1‖ < 1 / 2) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : z.re = 1 - (1 - z).re := by simp
  have h2 : (1 - z).re ≤ |(1 - z).re| := le_abs_self _
  have h3 : |(1 - z).re| ≤ ‖1 - z‖ := Complex.abs_re_le_norm _
  have h4 : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev _ _
  linarith

/-- A logarithm bound near `1`. -/
private theorem norm_log_le_of_norm_sub_one_le_half {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖Complex.log z‖ ≤ 3 / 4 := by
  let w : ℂ := z - 1
  have hw : ‖w‖ ≤ 1 / 2 := by simpa [w] using hz
  have hlog := Complex.norm_log_one_add_sub_self_le (z := w) (by linarith)
  have hw1 : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg w]
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖w‖) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hbound : ‖Complex.log (1 + w) - w‖ ≤ 1 / 4 := by
    have hprod := mul_le_mul hw1 hinv (inv_nonneg.mpr (by linarith))
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ 1 / 4 := by linarith
    exact hlog.trans h2
  have hrew : Complex.log z = Complex.log (1 + w) := by
    congr 1
    simp [w]
  rw [hrew]
  calc
    ‖Complex.log (1 + w)‖ = ‖(Complex.log (1 + w) - w) + w‖ := by ring_nf
    _ ≤ ‖Complex.log (1 + w) - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 1 / 4 + 1 / 2 := by linarith
    _ = 3 / 4 := by norm_num

/-- [kallenberg2021], Corollary 7.4, converse direction: a weak limit of compound Poisson laws is
infinitely divisible. -/
private theorem isInfinitelyDivisible_of_tendsto_compoundPoisson
    (ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hνfin : ∀ n, IsFiniteMeasure (ν n)) (_hν0 : ∀ n, ν n {0} = 0)
    (hρ : ∀ n, (ρ n : Measure (EuclideanSpace ℝ (Fin d))) = (ν n).compoundPoisson)
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hconv : Tendsto ρ atTop (𝓝 μ)) :
    (μ : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible := by
  intro m hm
  have hνm_fin (n : ℕ) : IsFiniteMeasure (((m : ℝ≥0∞)⁻¹) • ν n) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.pos_of_ne_zero hm)) (measure_lt_top _ _)
  let γ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n =>
    letI : IsFiniteMeasure (((m : ℝ≥0∞)⁻¹) • ν n) := hνm_fin n
    ⟨(((m : ℝ≥0∞)⁻¹) • ν n).compoundPoisson, isProbabilityMeasure_compoundPoisson _⟩
  have hγpow (n : ℕ) : (γ n : Measure (EuclideanSpace ℝ (Fin d))).convPower m = (ρ n : Measure (EuclideanSpace ℝ (Fin d))) := by
    haveI hfin : IsFiniteMeasure (((m : ℝ≥0∞)⁻¹) • ν n) := hνm_fin n
    haveI hνf : IsFiniteMeasure (ν n) := hνfin n
    haveI hprob_cp : IsProbabilityMeasure ((ν n).compoundPoisson) :=
      isProbabilityMeasure_compoundPoisson (ν n)
    haveI hfin_conv : IsFiniteMeasure ((γ n : Measure (EuclideanSpace ℝ (Fin d))).convPower m) :=
      isFiniteMeasure_convPower (γ n : Measure (EuclideanSpace ℝ (Fin d))) m
    apply Measure.ext_of_charFun
    funext u
    calc
      charFun ((γ n : Measure (EuclideanSpace ℝ (Fin d))).convPower m) u =
          charFun (γ n : Measure (EuclideanSpace ℝ (Fin d))) u ^ m :=
        charFun_convPower (γ n : Measure (EuclideanSpace ℝ (Fin d))) m u
      _ = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(((m : ℝ≥0∞)⁻¹) • ν n)) ^ m := by
        congr 1
        change charFun ((((m : ℝ≥0∞)⁻¹) • ν n).compoundPoisson) u = _
        exact charFun_compoundPoisson (((m : ℝ≥0∞)⁻¹) • ν n) u
      _ = cexp ((m : ℂ) * ∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂(((m : ℝ≥0∞)⁻¹) • ν n)) := by
        rw [← Complex.exp_nat_mul]
      _ = cexp (∫ x, (cexp (⟪u, x⟫ * I) - 1) ∂ν n) := by
        congr 1
        rw [integral_smul_measure]
        have hcast : (((m : ℝ≥0∞)⁻¹).toReal : ℂ) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
        rw [Complex.real_smul, hcast]
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        have hmm : (m : ℂ) * (((m : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
          push_cast
          field_simp
        rw [← mul_assoc, hmm, one_mul]
      _ = charFun ((ν n).compoundPoisson) u := (charFun_compoundPoisson (ν n) u).symm
      _ = charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) u := by rw [hρ n]
  have hγ_tight : IsTightMeasureSet (Set.range fun n => (γ n : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [Kallenberg.tight_iff_equicontinuousAt_charFun]
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hρ_char : ∀ u, Tendsto (fun n => charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) u)
        atTop (𝓝 (charFun (μ : Measure (EuclideanSpace ℝ (Fin d))) u)) :=
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hconv)
    have htight_ρ : IsTightMeasureSet (Set.range fun n => (ρ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
      MeasureTheory.isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt hρ_char
    have hunif_ρ : UniformEquicontinuous
        (fun n => charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d)))) :=
      Kallenberg.uniformEquicontinuous_charFun_of_tight ρ htight_ρ
    have hmR : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hm
    let δlog : ℝ := min (1 / 4) (ε / 4)
    have hδlog_pos : 0 < δlog := lt_min (by norm_num) (by positivity)
    have hlog_cont : ContinuousAt Complex.log (1 : ℂ) :=
      continuousAt_clog (by rw [Complex.mem_slitPlane_iff]; left; norm_num)
    obtain ⟨η, hη, hηball⟩ := Metric.continuousAt_iff.mp hlog_cont ((m : ℝ) * δlog)
      (by positivity)
    let η' : ℝ := min η (1 / 2)
    have hη'_pos : 0 < η' := lt_min hη (by norm_num)
    obtain ⟨δ, hδ, hδ_ρ⟩ := Metric.uniformEquicontinuous_iff.mp hunif_ρ η' hη'_pos
    refine ⟨δ, hδ, ?_⟩
    intro v hv n
    have hvδ : dist v 0 < δ := by simpa [dist_zero_right] using hv
    have hρ_small : ‖charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) v - 1‖ < η' := by
      have h := hδ_ρ v 0 hvδ n
      rw [dist_eq_norm', charFun_zero_prob, norm_sub_rev] at h
      exact h
    have hρ_slit : charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) v ∈ Complex.slitPlane := by
      apply mem_slitPlane_of_norm_sub_one_lt_half
      linarith [min_le_right η (1 / 2)]
    let U : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 δ
    let L : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
      Complex.log (charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) w)
    have hL_cont : ContinuousOn L U := by
      refine (continuous_charFun (μ := (ρ n : Measure (EuclideanSpace ℝ (Fin d))))).continuousOn.clog ?_
      intro w hw
      have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := hw
      have hwδ : dist w 0 < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      have h := hδ_ρ w 0 hwδ n
      rw [dist_eq_norm', charFun_zero_prob, norm_sub_rev] at h
      apply mem_slitPlane_of_norm_sub_one_lt_half
      linarith [min_le_right η (1 / 2)]
    have hL_zero : L 0 = 0 := by
      change Complex.log (charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) 0) = 0
      rw [charFun_zero_prob, Complex.log_one]
    let r : EuclideanSpace ℝ (Fin d) → ℂ := fun w => ((m : ℂ)⁻¹) * L w
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hr_mul (w : EuclideanSpace ℝ (Fin d)) : (m : ℂ) * r w = L w := by
      rw [show r w = (m : ℂ)⁻¹ * L w from rfl, ← mul_assoc, mul_inv_cancel₀ hmC, one_mul]
    have hρ_exp : ∀ w ∈ U, charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) w = cexp (r w) ^ m := by
      intro w hw
      have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := hw
      have hwδ : dist w 0 < δ := by simpa [Metric.mem_ball, dist_zero_right] using hw'
      have hsm := hδ_ρ w 0 hwδ n
      rw [dist_eq_norm', charFun_zero_prob, norm_sub_rev] at hsm
      have hslit : charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) w ∈ Complex.slitPlane := by
        apply mem_slitPlane_of_norm_sub_one_lt_half
        linarith [min_le_right η (1 / 2)]
      have hne : charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) w ≠ 0 :=
        Complex.slitPlane_ne_zero hslit
      rw [← Complex.exp_log hne, show Complex.log (charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) w) = L w from rfl,
        ← hr_mul w, Complex.exp_nat_mul]
    let phi : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
      charFun (γ n : Measure (EuclideanSpace ℝ (Fin d))) w
    have hphi_pow : ∀ w ∈ U, phi w ^ m = cexp (r w) ^ m := by
      intro w hw
      haveI hfin_conv2 : IsFiniteMeasure ((γ n : Measure (EuclideanSpace ℝ (Fin d))).convPower m) :=
        isFiniteMeasure_convPower (γ n : Measure (EuclideanSpace ℝ (Fin d))) m
      rw [← hρ_exp w hw, ← charFun_convPower (γ n : Measure (EuclideanSpace ℝ (Fin d))) m w,
        hγpow n]
    have hcexp_cont : ContinuousOn (fun w => cexp (r w)) U :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hL_cont)
    let H : EuclideanSpace ℝ (Fin d) → ℂ := fun w => phi w * (cexp (r w))⁻¹
    have hH_cont : ContinuousOn H U :=
      (continuous_charFun (μ := (γ n : Measure (EuclideanSpace ℝ (Fin d))))).continuousOn.mul
        (hcexp_cont.inv₀ (fun w _ => Complex.exp_ne_zero (r w)))
    have hH_pow : ∀ w ∈ U, H w ^ m = 1 := by
      intro w hw
      have hphieq := hphi_pow w hw
      have hne : cexp (r w) ^ m ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      change (phi w * (cexp (r w))⁻¹) ^ m = 1
      rw [mul_pow, inv_pow, hphieq, mul_inv_cancel₀ hne]
    have hH_zero : H 0 = 1 := by
      have hphi0 : phi 0 = 1 := by
        change charFun (γ n : Measure (EuclideanSpace ℝ (Fin d))) 0 = 1
        exact charFun_zero_prob
      have hr0 : r 0 = 0 := by
        change ((m : ℂ)⁻¹) * L 0 = 0
        rw [hL_zero, mul_zero]
      change phi 0 * (cexp (r 0))⁻¹ = 1
      rw [hphi0, hr0, Complex.exp_zero, inv_one, mul_one]
    haveI : NeZero m := ⟨hm⟩
    have hTfin : {z : ℂ | z ^ m = 1}.Finite := by
      have hrange : {z : ℂ | z ^ m = 1} =
          Set.range (fun u : rootsOfUnity m ℂ => ((u : ℂˣ) : ℂ)) := by
        ext z
        constructor
        · intro hz
          exact ⟨rootsOfUnity.mkOfPowEq z hz, by simp⟩
        · rintro ⟨u, rfl⟩
          exact (mem_rootsOfUnity' m (u : ℂˣ)).mp u.2
      rw [hrange]
      exact Set.finite_range _
    have hH_const : ∀ w ∈ U, H w = 1 := by
      intro w hw
      have hdisj : IsDiscrete {z : ℂ | z ^ m = 1} := hTfin.isDiscrete
      have hmaps : Set.MapsTo H U {z : ℂ | z ^ m = 1} := fun w hw => hH_pow w hw
      have hUc : IsPreconnected U := Metric.isPreconnected_ball
      have hconst := hUc.constant_of_mapsTo hdisj hH_cont hmaps (Metric.mem_ball_self hδ) hw
      exact hconst.symm.trans hH_zero
    have hphi_eq : phi v = cexp (r v) := by
      have hvU : v ∈ U := by
        rw [Metric.mem_ball, dist_zero_right]
        simpa using hv
      have hv1 : H v = 1 := hH_const v hvU
      have hne : cexp (r v) ≠ 0 := Complex.exp_ne_zero _
      change phi v * (cexp (r v))⁻¹ = 1 at hv1
      calc
        phi v = (phi v * (cexp (r v))⁻¹) * cexp (r v) := by
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
        _ = 1 * cexp (r v) := by rw [hv1]
        _ = cexp (r v) := one_mul _
    have hLv : ‖L v‖ < (m : ℝ) * δlog := by
      have hlt : dist (charFun (ρ n : Measure (EuclideanSpace ℝ (Fin d))) v) (1 : ℂ) < η := by
        rw [dist_eq_norm', norm_sub_rev]
        exact lt_of_lt_of_le hρ_small (min_le_left _ _)
      have h := hηball hlt
      rw [Complex.log_one, dist_eq_norm'] at h
      rw [zero_sub, norm_neg] at h
      exact h
    have hr_norm : ‖r v‖ < δlog := by
      rw [show r v = (m : ℂ)⁻¹ * L v from rfl, norm_mul]
      have hmnorm : ‖(m : ℂ)⁻¹‖ = ((m : ℝ))⁻¹ := by
        have hcast : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast
          field_simp
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hmnorm, inv_mul_lt_iff₀ hmR]
      exact hLv
    have hr_small : ‖r v‖ < 1 := by
      have : δlog ≤ 1 / 4 := min_le_left _ _
      linarith
    have hr_eps : ‖r v‖ < ε / 4 := by
      have : δlog ≤ ε / 4 := min_le_right _ _
      linarith
    have hdist : dist (charFun (γ n : Measure (EuclideanSpace ℝ (Fin d))) 0)
        (charFun (γ n : Measure (EuclideanSpace ℝ (Fin d))) v) < ε := by
      rw [dist_eq_norm', charFun_zero_prob]
      change ‖phi v - 1‖ < ε
      rw [hphi_eq]
      have hexp_le := Complex.norm_exp_sub_one_le (x := r v) (le_of_lt hr_small)
      linarith
    exact hdist
  obtain ⟨further, γ_lim, hfurther, hγ_lim⟩ :=
    Kallenberg.subsequence_weak_limit_of_tight γ hγ_tight (fun n => n) strictMono_id
  have hγpow_lim : (γ_lim : Measure (EuclideanSpace ℝ (Fin d))).convPower m =
      (μ : Measure (EuclideanSpace ℝ (Fin d))) := by
    haveI hfin_lim : IsFiniteMeasure
        ((γ_lim : Measure (EuclideanSpace ℝ (Fin d))).convPower m) :=
      isFiniteMeasure_convPower (γ_lim : Measure (EuclideanSpace ℝ (Fin d))) m
    apply Measure.ext_of_charFun
    funext u
    have hlim_char := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hγ_lim) u
    have hlim_ρ := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
      (hconv.comp hfurther.tendsto_atTop)) u
    have h1 : Tendsto (fun k => charFun
        ((γ (further k) : Measure (EuclideanSpace ℝ (Fin d))).convPower m) u) atTop
        (𝓝 (charFun (γ_lim : Measure (EuclideanSpace ℝ (Fin d))) u ^ m)) := by
      have := hlim_char.pow m
      simpa [charFun_convPower] using this
    have h3 : ∀ k, charFun ((γ (further k) : Measure (EuclideanSpace ℝ (Fin d))).convPower m) u =
        charFun (ρ (further k) : Measure (EuclideanSpace ℝ (Fin d))) u := by
      intro k
      rw [hγpow (further k)]
    have h1' : Tendsto (fun k => charFun
        (ρ (further k) : Measure (EuclideanSpace ℝ (Fin d))) u) atTop
        (𝓝 (charFun (γ_lim : Measure (EuclideanSpace ℝ (Fin d))) u ^ m)) := by
      simpa [h3] using h1
    have heq : charFun (γ_lim : Measure (EuclideanSpace ℝ (Fin d))) u ^ m =
        charFun (μ : Measure (EuclideanSpace ℝ (Fin d))) u :=
      tendsto_nhds_unique h1' hlim_ρ
    rw [charFun_convPower, heq]
  exact ⟨(γ_lim : Measure (EuclideanSpace ℝ (Fin d))), inferInstance, hγpow_lim⟩

/-- [kallenberg2021], Corollary 7.4, forward direction: an infinitely divisible law is a weak
limit of compound Poisson laws. -/
private theorem exists_tendsto_compoundPoisson_of_isInfinitelyDivisible
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hdiv : (μ : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible) :
    ∃ (ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
      (ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
      (∀ n, IsFiniteMeasure (ν n) ∧ ν n {0} = 0) ∧
        (∀ n, (ρ n : Measure (EuclideanSpace ℝ (Fin d))) = (ν n).compoundPoisson) ∧
        Tendsto ρ atTop (𝓝 μ) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hroot : ∀ n : ℕ, ∃ γ : ProbabilityMeasure E, (γ : Measure E).convPower (n + 1) = μ := by
    intro n
    obtain ⟨γ, hγprob, hγpow⟩ := hdiv (n + 1) (Nat.succ_ne_zero n)
    exact ⟨⟨γ, hγprob⟩, hγpow⟩
  let γ : ℕ → ProbabilityMeasure E := fun n => Classical.choose (hroot n)
  have hγ (n : ℕ) : (γ n : Measure E).convPower (n + 1) = (μ : Measure E) :=
    Classical.choose_spec (hroot n)
  haveI hprob_cp_gamma : ∀ n : ℕ, IsProbabilityMeasure ((γ n : Measure E).compoundPoisson) :=
    fun n => isProbabilityMeasure_compoundPoisson _
  let P : Measure (ℕ × ℕ → E) :=
    Measure.infinitePi (fun p : ℕ × ℕ => (γ p.1 : Measure E))
  let P' : Measure (ℕ × ℕ → E) :=
    Measure.infinitePi (fun p : ℕ × ℕ => (γ p.1 : Measure E).compoundPoisson)
  haveI : IsProbabilityMeasure P := inferInstance
  haveI : IsProbabilityMeasure P' := inferInstance
  let ξ : (n : ℕ) → Fin (n + 1) → (ℕ × ℕ → E) → E := fun n j ω => ω (n, j.1)
  let ξ' : (n : ℕ) → Fin (n + 1) → (ℕ × ℕ → E) → E := fun n j ω' => ω' (n, j.1)
  have hcoord : iIndepFun (fun p : ℕ × ℕ => fun ω : ℕ × ℕ → E => ω p) P := by
    have := iIndepFun_infinitePi (Ω := fun _ : ℕ × ℕ => E)
      (P := fun p : ℕ × ℕ => (γ p.1 : Measure E))
      (X := fun _ : ℕ × ℕ => id) (fun _ => measurable_id)
    simpa using this
  have hcoord' : iIndepFun (fun p : ℕ × ℕ => fun ω : ℕ × ℕ → E => ω p) P' := by
    have := iIndepFun_infinitePi (Ω := fun _ : ℕ × ℕ => E)
      (P := fun p : ℕ × ℕ => (γ p.1 : Measure E).compoundPoisson)
      (X := fun _ : ℕ × ℕ => id) (fun _ => measurable_id)
    simpa using this
  have hrow_indep : ∀ n : ℕ, iIndepFun (ξ n) P := by
    intro n
    exact hcoord.precomp (g := fun j : Fin (n + 1) => (n, j.1)) (by
      intro a b h
      exact Fin.ext (Prod.mk.inj h).2)
  have hrow_indep' : ∀ n : ℕ, iIndepFun (ξ' n) P' := by
    intro n
    exact hcoord'.precomp (g := fun j : Fin (n + 1) => (n, j.1)) (by
      intro a b h
      exact Fin.ext (Prod.mk.inj h).2)
  have hiid : IsIIDArray ξ P := by
    refine ⟨?_, hrow_indep, ?_, ?_⟩
    · intro n j
      exact measurable_pi_apply (n, j.1)
    · intro n i j
      refine ⟨(measurable_pi_apply (n, i.1)).aemeasurable,
        (measurable_pi_apply (n, j.1)).aemeasurable, ?_⟩
      change P.map (fun ω : ℕ × ℕ → E => ω (n, i.1)) =
        P.map (fun ω : ℕ × ℕ → E => ω (n, j.1))
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    · exact tendsto_add_atTop_nat 1
  have hlaw : ∀ n j, HasLaw (ξ' n j) ((P.map (ξ n j)).compoundPoisson) P' := by
    intro n j
    refine ⟨(measurable_pi_apply (n, j.1)).aemeasurable, ?_⟩
    change P'.map (fun ω' : ℕ × ℕ → E => ω' (n, j.1)) =
      (P.map (fun ω : ℕ × ℕ → E => ω (n, j.1))).compoundPoisson
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hμ : ∀ n, HasLaw (fun ω => ∑ j : Fin (n + 1), ξ n j ω) (μ : Measure E) P := by
    intro n
    have hsum_meas : Measurable (fun ω : ℕ × ℕ → E => ∑ j : Fin (n + 1), ξ n j ω) :=
      Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply (n, j.1)
    refine ⟨hsum_meas.aemeasurable, ?_⟩
    haveI : IsProbabilityMeasure (P.map (fun ω => ∑ j : Fin (n + 1), ξ n j ω)) :=
      isProbabilityMeasure_map_of_aemeasurable hsum_meas.aemeasurable
    apply Measure.ext_of_charFun
    funext u
    rw [(hrow_indep n).charFun_map_fun_sum_eq_prod
      (fun j => (hiid.measurable n j).aemeasurable), Finset.prod_apply]
    have hterm : ∀ j : Fin (n + 1), charFun (P.map (ξ n j)) u = charFun (γ n : Measure E) u := by
      intro j
      have hmap : P.map (ξ n j) = (γ n : Measure E) :=
        Measure.infinitePi_map_eval (fun p : ℕ × ℕ => (γ p.1 : Measure E)) (n, j.1)
      rw [hmap]
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    haveI : IsFiniteMeasure (γ n : Measure E) := inferInstance
    haveI : IsFiniteMeasure ((γ n : Measure E).convPower (n + 1)) :=
      isFiniteMeasure_convPower _ (n + 1)
    rw [← charFun_convPower (γ n : Measure E) (n + 1) u, hγ n]
  let ρ : ℕ → ProbabilityMeasure E := fun n =>
    letI : IsProbabilityMeasure ((γ n : Measure E).compoundPoisson) :=
      isProbabilityMeasure_compoundPoisson _
    ⟨((γ n : Measure E).compoundPoisson).convPower (n + 1),
      isProbabilityMeasure_convPower _ (n + 1)⟩
  have hμ' : ∀ n, HasLaw (fun ω' => ∑ j : Fin (n + 1), ξ' n j ω') (ρ n) P' := by
    intro n
    have hsum_meas : Measurable (fun ω' : ℕ × ℕ → E => ∑ j : Fin (n + 1), ξ' n j ω') :=
      Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply (n, j.1)
    refine ⟨hsum_meas.aemeasurable, ?_⟩
    haveI : IsProbabilityMeasure (P'.map (fun ω' => ∑ j : Fin (n + 1), ξ' n j ω')) :=
      isProbabilityMeasure_map_of_aemeasurable hsum_meas.aemeasurable
    apply Measure.ext_of_charFun
    funext u
    rw [(hrow_indep' n).charFun_map_fun_sum_eq_prod
      (fun j => (measurable_pi_apply (n, j.1)).aemeasurable), Finset.prod_apply]
    have hterm : ∀ j : Fin (n + 1), charFun (P'.map (ξ' n j)) u =
        charFun ((γ n : Measure E).compoundPoisson) u := by
      intro j
      have hmap : P'.map (ξ' n j) = (γ n : Measure E).compoundPoisson :=
        Measure.infinitePi_map_eval (fun p : ℕ × ℕ => (γ p.1 : Measure E).compoundPoisson) (n, j.1)
      rw [hmap]
    simp_rw [hterm]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    haveI hprob_cp : IsProbabilityMeasure ((γ n : Measure E).compoundPoisson) :=
      isProbabilityMeasure_compoundPoisson _
    haveI hprob_pow : IsProbabilityMeasure (((γ n : Measure E).compoundPoisson).convPower (n + 1)) :=
      isProbabilityMeasure_convPower _ (n + 1)
    change charFun ((γ n : Measure E).compoundPoisson) u ^ (n + 1) =
      charFun (((γ n : Measure E).compoundPoisson).convPower (n + 1)) u
    rw [charFun_convPower]
  have hsub := subseqEquiv_compoundPoisson_of_iid (μ := fun _ => μ) (μ' := ρ)
    hiid hrow_indep' hlaw hμ hμ'
  have hconv : Tendsto ρ atTop (𝓝 μ) := by
    have := (hsub id strictMono_id μ).mp tendsto_const_nhds
    simpa using this
  let ν : ℕ → Measure E := fun n =>
    (((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)).restrict {0}ᶜ
  refine ⟨ν, ρ, ?_, ?_, hconv⟩
  · intro n
    haveI hfin_raw : IsFiniteMeasure (((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)) := by
      constructor
      rw [Measure.smul_apply, smul_eq_mul, measure_univ]
      exact ENNReal.mul_lt_top (by simp) ENNReal.one_lt_top
    constructor
    · constructor
      rw [Measure.restrict_apply MeasurableSet.univ]
      exact (measure_mono Set.inter_subset_left).trans_lt (measure_lt_top _ _)
    · rw [Measure.restrict_apply (measurableSet_singleton (0 : E))]
      have : ({0} : Set E) ∩ {0}ᶜ = ∅ := Set.inter_compl_self {0}
      rw [this, measure_empty]
  · intro n
    haveI hfin_raw : IsFiniteMeasure (((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)) := by
      constructor
      rw [Measure.smul_apply, smul_eq_mul, measure_univ]
      exact ENNReal.mul_lt_top (by simp) ENNReal.one_lt_top
    rw [show ν n = (((n + 1 : ℕ) : ℝ≥0∞) • (γ n : Measure E)).restrict {0}ᶜ from rfl,
      compoundPoisson_restrict_compl_zero]
    haveI : IsProbabilityMeasure (γ n : Measure E) := inferInstance
    rw [compoundPoisson_smul_eq_convPower]
    rfl

/-- [kallenberg2021], Corollary 7.4: a law is infinitely divisible iff it is a weak limit of
compound Poisson laws. The zero characteristic measure is allowed. -/
theorem isInfinitelyDivisible_iff_exists_tendsto_compoundPoisson
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    (μ : Measure (EuclideanSpace ℝ (Fin d))).IsInfinitelyDivisible ↔
      ∃ (ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
        (ρ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))),
        (∀ n, IsFiniteMeasure (ν n) ∧ ν n {0} = 0) ∧
          (∀ n, (ρ n : Measure (EuclideanSpace ℝ (Fin d))) = (ν n).compoundPoisson) ∧
          Tendsto ρ atTop (𝓝 μ) := by
  constructor
  · exact exists_tendsto_compoundPoisson_of_isInfinitelyDivisible μ
  · rintro ⟨ν, ρ, hfin0, hρ, hconv⟩
    exact isInfinitelyDivisible_of_tendsto_compoundPoisson ν ρ (fun n => (hfin0 n).1)
      (fun n => (hfin0 n).2) hρ μ hconv

end Kallenberg.Internal.InfinitelyDivisible
