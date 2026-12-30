/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.JumpProcess.BienaymeDefinitions

/-! # Auxiliary results ([kallenberg2021], 13.15 and 13.14 (i))

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Bienayme`: the law of `X n` is
`(bienaymeKernel ν ^ n) 1`, the generating functions and the first two moments follow by recursion
on the powers of the kernel, and the extinction probability is the limit of `P(X n = 0)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Integrals for the powers of the one-step kernel -/

section Kernels

variable (ν : Measure ℕ)

/-- The one-step kernel at `j` is the `j`-th convolution power of the offspring law. -/
theorem bienaymeKernel_apply_eq_convPower (j : ℕ) : bienaymeKernel ν j = ν.convPower j := rfl

/-- Two-step integration: `∫ g d(κ^(k + n)) j = ∫ (∫ g d(κ^n) b) (κ^k) j (db)`. -/
theorem lintegral_kernel_pow_add (κ : Kernel ℕ ℕ) (g : ℕ → ℝ≥0∞) (k n j : ℕ) :
    ∫⁻ y, g y ∂((κ ^ (k + n)) j) = ∫⁻ b, ∫⁻ y, g y ∂((κ ^ n) b) ∂((κ ^ k) j) := by
  rw [add_comm, Kernel.pow_add, Kernel.lintegral_comp _ _ _ (by fun_prop)]

/-- The generating function of a convolution power is the power of the generating function. -/
theorem lintegral_pow_convPower [IsProbabilityMeasure ν] (t : ℝ≥0∞) (j : ℕ) :
    ∫⁻ y, t ^ y ∂(ν.convPower j) = (∫⁻ y, t ^ y ∂ν) ^ j := by
  induction j with
  | zero => simp [Measure.convPower]
  | succ j ih =>
    rw [Measure.convPower, Measure.lintegral_conv (by fun_prop)]
    simp only [pow_add]
    simp_rw [lintegral_const_mul _ (measurable_of_countable (fun y : ℕ ↦ t ^ y))]
    rw [lintegral_mul_const _ (by fun_prop), ih, pow_one]

variable [IsProbabilityMeasure ν]

/-- The convolution powers of a probability measure on `ℕ` are probability measures. -/
theorem isProbabilityMeasure_convPower_nat (j : ℕ) : IsProbabilityMeasure (ν.convPower j) :=
  (isMarkovKernel_bienaymeKernel ν).isProbabilityMeasure j

omit [IsProbabilityMeasure ν] in
/-- The one-step kernel at `1` is the offspring law. -/
theorem bienaymeKernel_one_eq : bienaymeKernel ν 1 = ν := by
  rw [bienaymeKernel_apply_eq_convPower, Measure.convPower, Measure.convPower, Measure.dirac_zero_conv]

/-- Branching for the generating functions: `∫ t^y d(κ^n) j = (∫ t^y d(κ^n) 1)^j`. -/
theorem lintegral_pow_bienaymeKernel_pow (t : ℝ≥0∞) (n j : ℕ) :
    ∫⁻ y, t ^ y ∂((bienaymeKernel ν ^ n) j) = (∫⁻ y, t ^ y ∂((bienaymeKernel ν ^ n) 1)) ^ j := by
  induction n generalizing j with
  | zero =>
    have h (i : ℕ) : (bienaymeKernel ν ^ 0) i = Measure.dirac i := by
      rw [pow_zero]; exact Kernel.id_apply i
    rw [h, h]
    simp
  | succ n ih =>
    have h (i : ℕ) : ∫⁻ y, t ^ y ∂((bienaymeKernel ν ^ (n + 1)) i) =
        (∫⁻ b, (∫⁻ y, t ^ y ∂((bienaymeKernel ν ^ n) 1)) ^ b ∂ν) ^ i := by
      rw [add_comm n 1, lintegral_kernel_pow_add, lintegral_congr fun b ↦ ih b, pow_one,
        bienaymeKernel_apply_eq_convPower, lintegral_pow_convPower]
    rw [h j, h 1, pow_one]

/-- The mean of a convolution power. -/
theorem lintegral_id_convPower (j : ℕ) :
    ∫⁻ y, (y : ℝ≥0∞) ∂(ν.convPower j) = j * ∫⁻ y, (y : ℝ≥0∞) ∂ν := by
  induction j with
  | zero => simp [Measure.convPower]
  | succ j ih =>
    have := isProbabilityMeasure_convPower_nat ν j
    have h (x : ℕ) : ∫⁻ y, ((x + y : ℕ) : ℝ≥0∞) ∂ν = x + ∫⁻ y, (y : ℝ≥0∞) ∂ν := by
      simp only [Nat.cast_add]
      rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one]
    rw [Measure.convPower, Measure.lintegral_conv (by fun_prop), lintegral_congr h,
      lintegral_add_left (by fun_prop), ih, lintegral_const, measure_univ, mul_one, Nat.cast_succ, add_mul,
      one_mul]

/-- The second moment of a convolution power, written without subtraction. -/
theorem lintegral_sq_convPower (j : ℕ) :
    ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂(ν.convPower j) + j * (∫⁻ y, (y : ℝ≥0∞) ∂ν) ^ 2 =
      j * ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂ν + (j : ℝ≥0∞) ^ 2 * (∫⁻ y, (y : ℝ≥0∞) ∂ν) ^ 2 := by
  induction j with
  | zero => simp [Measure.convPower]
  | succ j ih =>
    have := isProbabilityMeasure_convPower_nat ν j
    have h1 (x : ℕ) : ∫⁻ y, ((x + y : ℕ) : ℝ≥0∞) ^ 2 ∂ν = (x : ℝ≥0∞) ^ 2 +
        (2 * x * ∫⁻ y, (y : ℝ≥0∞) ∂ν + ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂ν) := by
      have h (y : ℕ) : ((x + y : ℕ) : ℝ≥0∞) ^ 2 = (x : ℝ≥0∞) ^ 2 + (2 * x * y + (y : ℝ≥0∞) ^ 2) := by
        push_cast; ring
      rw [lintegral_congr h, lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
        lintegral_const_mul _ (by fun_prop), lintegral_const, measure_univ, mul_one]
    have h2 : ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂(ν.convPower (j + 1)) = ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂(ν.convPower j) +
        (2 * (j * ∫⁻ y, (y : ℝ≥0∞) ∂ν) * ∫⁻ y, (y : ℝ≥0∞) ∂ν + ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂ν) := by
      rw [Measure.convPower, Measure.lintegral_conv (by fun_prop), lintegral_congr h1,
        lintegral_add_left (by fun_prop), lintegral_add_right _ (by fun_prop),
        lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_id_convPower, lintegral_const, measure_univ, mul_one]
    rw [h2]
    generalize ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂(ν.convPower j) = A at ih ⊢
    generalize ∫⁻ y, (y : ℝ≥0∞) ^ 2 ∂ν = S at ih ⊢
    generalize ∫⁻ y, (y : ℝ≥0∞) ∂ν = M at ih ⊢
    push_cast
    calc A + (2 * (j * M) * M + S) + (j + 1) * M ^ 2
        = (A + j * M ^ 2) + (2 * j * M ^ 2 + S + M ^ 2) := by ring
      _ = (j + 1) * S + (j + 1) ^ 2 * M ^ 2 := by rw [ih]; ring

end Kernels

/-! ### Generating functions of a variable -/

section Pgf

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- On `[0, 1]` the integrand of the generating function is integrable. -/
theorem integrable_pow_natCast {Y : Ω → ℕ} (hY : Measurable Y) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ s ^ Y ω) P :=
  (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]
    exact pow_le_one₀ hs.1 hs.2)

omit [IsProbabilityMeasure P] in
/-- The generating function is nonnegative on `[0, ∞)`. -/
theorem pgf_nonneg (Y : Ω → ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pgf Y P s :=
  integral_nonneg fun _ ↦ pow_nonneg hs _

/-- The generating function as an integral in `[0, ∞]`. -/
theorem ofReal_pgf_eq_lintegral {Y : Ω → ℕ} (hY : Measurable Y) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (pgf Y P s) = ∫⁻ ω, ENNReal.ofReal s ^ Y ω ∂P := by
  rw [pgf, ofReal_integral_eq_lintegral_ofReal (integrable_pow_natCast hY hs)
    (ae_of_all _ fun ω ↦ pow_nonneg hs.1 _)]
  simp_rw [ENNReal.ofReal_pow hs.1]

/-- The generating function is nondecreasing on `[0, 1]`. -/
theorem pgf_le_pgf {Y : Ω → ℕ} (hY : Measurable Y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    pgf Y P a ≤ pgf Y P b :=
  integral_mono (integrable_pow_natCast hY ⟨ha, hab.trans hb⟩) (integrable_pow_natCast hY ⟨ha.trans hab, hb⟩)
    fun _ ↦ pow_le_pow_left₀ ha hab _

/-- The generating function is sequentially continuous on `[0, 1]`. -/
theorem tendsto_pgf {Y : Ω → ℕ} (hY : Measurable Y) {u : ℕ → ℝ} {s : ℝ} (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto u atTop (𝓝 s)) : Tendsto (fun n ↦ pgf Y P (u n)) atTop (𝓝 (pgf Y P s)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ by fun_prop)
    (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ h.pow _)
  rw [Real.norm_of_nonneg (pow_nonneg (hu n).1 _)]
  exact pow_le_one₀ (hu n).1 (hu n).2

/-- Check of `pgf`: on `[0, 1]` it is the power series with coefficients `P(X = k)`. Its value at
`0` is `P(X = 0)`, and its value at `1` is `1`. -/
theorem pgf_eq_tsum {X : Ω → ℕ} (hX : AEMeasurable X P) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasSum (fun k : ℕ ↦ P.real {ω | X ω = k} * s ^ k) (pgf X P s)) ∧
      pgf X P 0 = P.real {ω | X ω = 0} ∧ pgf X P 1 = 1 := by
  have h : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasSum (fun k : ℕ ↦ P.real {ω | X ω = k} * s ^ k) (pgf X P s) := by
    intro s hs
    have hint : Integrable (fun y : ℕ ↦ s ^ y) (P.map X) := integrable_pow_natCast measurable_id hs
    have h1 := hasSum_integral_iUnion (μ := P.map X) (f := fun y : ℕ ↦ s ^ y) (s := fun k : ℕ ↦ {k})
      (fun k ↦ measurableSet_singleton k)
      (fun i j hij ↦ Set.disjoint_singleton.2 hij) hint.integrableOn
    rw [Set.iUnion_of_singleton, Measure.restrict_univ,
      integral_map hX (measurable_of_countable _).aestronglyMeasurable] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [integral_singleton, smul_eq_mul, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k)]
    rfl
  refine ⟨h, ?_, by simp [pgf]⟩
  refine (h 0 ⟨le_rfl, zero_le_one⟩).unique ?_
  have h0 := hasSum_single (f := fun k : ℕ ↦ P.real {ω | X ω = k} * (0 : ℝ) ^ k) 0
    fun k hk ↦ by simp [hk]
  simpa using h0

/-- If the mean, possibly infinite, is larger than `1`, then the generating function is below the
diagonal at some point of `(0, 1)`. -/
theorem exists_pgf_lt_self {Y : Ω → ℕ} (hY : Measurable Y) (h : 1 < ∫⁻ ω, (Y ω : ℝ≥0∞) ∂P) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, pgf Y P s < s := by
  obtain ⟨u, hu, hu01, hu1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have hlim : Tendsto (fun n ↦ ∫⁻ ω, ∑ i ∈ Finset.range (Y ω), ENNReal.ofReal (u n) ^ i ∂P) atTop
      (𝓝 (∫⁻ ω, (Y ω : ℝ≥0∞) ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ ((measurable_of_countable
        fun k : ℕ ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (u n) ^ i).comp hY).aemeasurable)
      (ae_of_all _ fun ω a b hab ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (hu.monotone hab)) i
    · have h1 : Tendsto (fun n ↦ ENNReal.ofReal (u n)) atTop (𝓝 1) := by
        simpa using ENNReal.tendsto_ofReal hu1
      have h2 := tendsto_finsetSum (Finset.range (Y ω)) fun i _ ↦ ENNReal.Tendsto.pow (n := i) h1
      simpa using h2
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds h)).exists
  have hs := hu01 n
  have hsI : u n ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  refine ⟨u n, hs, ?_⟩
  have h3 : ENNReal.ofReal (1 - u n) * ∫⁻ ω, ∑ i ∈ Finset.range (Y ω), ENNReal.ofReal (u n) ^ i ∂P =
      ENNReal.ofReal (1 - pgf Y P (u n)) := by
    have h4 : 1 - pgf Y P (u n) = ∫ ω, (1 - u n ^ Y ω) ∂P := by
      rw [integral_sub (integrable_const _) (integrable_pow_natCast hY hsI)]
      simp [pgf]
    rw [h4, ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ 1 - u n ^ Y ω)
      ((integrable_const _).sub (integrable_pow_natCast hY hsI))
      (ae_of_all _ fun ω ↦ sub_nonneg.2 (pow_le_one₀ hsI.1 hsI.2)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [← mul_neg_geom_sum, ENNReal.ofReal_mul (sub_nonneg.2 hsI.2),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ pow_nonneg hsI.1 _]
    simp_rw [ENNReal.ofReal_pow hsI.1]
  have h5 : ENNReal.ofReal (1 - u n) < ENNReal.ofReal (1 - pgf Y P (u n)) := by
    rw [← h3]
    have h6 := ENNReal.mul_right_strictMono (ENNReal.ofReal_pos.2 (sub_pos.2 hs.2)).ne' ENNReal.ofReal_ne_top hn
    simpa using h6
  have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sub_nonneg.2 hsI.2)).1 h5
  linarith

/-- If the mean is at most `1` and the generating function has a fixed point in `[0, 1)`, then the
variable is almost surely `1`. -/
theorem ae_eq_one_of_pgf_eq_self {Y : Ω → ℕ} (hY : Measurable Y) (h : ∫⁻ ω, (Y ω : ℝ≥0∞) ∂P ≤ 1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hs : pgf Y P s = s) : ∀ᵐ ω ∂P, Y ω = 1 := by
  have hm : AEMeasurable (fun ω ↦ (Y ω : ℝ≥0∞)) P := by fun_prop
  have hint : Integrable (fun ω ↦ (Y ω : ℝ)) P := by
    simpa using (integrable_toReal_iff hm (ae_of_all _ fun ω ↦ ENNReal.natCast_ne_top _)).2
      (h.trans_lt ENNReal.one_lt_top).ne
  have hE : ∫ ω, (Y ω : ℝ) ∂P ≤ 1 := by
    have h1 := integral_toReal hm (ae_of_all _ fun ω ↦ ENNReal.natCast_lt_top _)
    simp only [ENNReal.toReal_natCast] at h1
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
  have hp := integrable_pow_natCast (P := P) hY ⟨hs0, hs1.le⟩
  have hl : Integrable (fun ω ↦ 1 + (Y ω : ℝ) * (s - 1)) P := (integrable_const _).add (hint.mul_const _)
  have hnn : 0 ≤ fun ω ↦ s ^ Y ω - (1 + (Y ω : ℝ) * (s - 1)) := fun ω ↦
    sub_nonneg.2 (one_add_mul_sub_le_pow (by linarith) _)
  have hI : ∫ ω, (s ^ Y ω - (1 + (Y ω : ℝ) * (s - 1))) ∂P = (1 - s) * (∫ ω, (Y ω : ℝ) ∂P - 1) := by
    rw [integral_sub hp hl, integral_add (integrable_const _) (hint.mul_const _), integral_mul_const]
    change pgf Y P s - _ = _
    rw [hs, integral_const, probReal_univ, one_smul]
    ring
  have hI0 : 0 ≤ (1 - s) * (∫ ω, (Y ω : ℝ) ∂P - 1) := hI ▸ integral_nonneg hnn
  have hE1 : ∫ ω, (Y ω : ℝ) ∂P = 1 := le_antisymm hE (by nlinarith)
  rw [hE1, sub_self, mul_zero] at hI
  have hle : ∀ᵐ ω ∂P, Y ω ≤ 1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnn (hp.sub hl)).1 hI] with ω hω
    by_contra hlt
    obtain ⟨j, hj⟩ : ∃ j, Y ω = j + 1 + 1 := ⟨Y ω - 2, by omega⟩
    have h1 := one_add_mul_sub_le_pow (a := s) (by linarith) (j + 1)
    have h2 := mul_le_mul_of_nonneg_left h1 hs0
    simp only [Pi.zero_apply, hj, pow_succ' s (j + 1)] at hω
    push_cast at hω h2
    have h3 : 0 < ((j : ℝ) + 1) * (1 - s) ^ 2 := by
      have := sub_pos.2 hs1
      positivity
    nlinarith
  have hnn' : 0 ≤ᵐ[P] fun ω ↦ 1 - (Y ω : ℝ) := hle.mono fun ω hω ↦ sub_nonneg.2 (by exact_mod_cast hω)
  have hI' : ∫ ω, (1 - (Y ω : ℝ)) ∂P = 0 := by
    rw [integral_sub (integrable_const _) hint, hE1]
    simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn' ((integrable_const _).sub hint)).1 hI'] with ω hω
  have h1 : 1 - (Y ω : ℝ) = 0 := hω
  exact_mod_cast (sub_eq_zero.1 h1).symm

omit [IsProbabilityMeasure P] in
/-- For a variable with values in `ℕ`, square integrability and the first two moments, read in
`[0, ∞]`. -/
theorem memLp_two_natCast_iff {Y : Ω → ℕ} (hY : Measurable Y) :
    (MemLp (fun ω ↦ (Y ω : ℝ)) 2 P ↔ ∫⁻ ω, (Y ω : ℝ≥0∞) ^ 2 ∂P ≠ ∞) ∧
      ∫ ω, (Y ω : ℝ) ∂P = (∫⁻ ω, (Y ω : ℝ≥0∞) ∂P).toReal ∧
      ∫ ω, (Y ω : ℝ) ^ 2 ∂P = (∫⁻ ω, (Y ω : ℝ≥0∞) ^ 2 ∂P).toReal := by
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_two_iff_integrable_sq (by fun_prop), ← integrable_toReal_iff (by fun_prop)
      (ae_of_all _ fun ω ↦ ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
    simp
  · rw [← integral_toReal (by fun_prop) (ae_of_all _ fun ω ↦ ENNReal.natCast_lt_top _)]
    simp
  · rw [← integral_toReal (by fun_prop) (ae_of_all _ fun ω ↦ ENNReal.pow_lt_top (ENNReal.natCast_lt_top _))]
    simp

end Pgf

/-! ### 13.15: the process -/

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℕ}
  [IsProbabilityMeasure ν] {X : ℕ → Ω → ℕ} {𝓕 : Filtration ℕ m}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
/-- The generation sizes of a Bienaymé process are measurable. -/
theorem measurable_of_isBienaymeProcess (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) : Measurable (X n) :=
  (hX.hasTransitionKernels.adapted n).mono (𝓕.le n) le_rfl

omit [IsProbabilityMeasure ν] in
/-- The law of the `n`-th generation of a Bienaymé process is `(κ^n) 1`. -/
theorem map_eq_bienaymeKernel_pow (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    P.map (X n) = (bienaymeKernel ν ^ n) 1 := by
  have h0 : P.map (X 0) = Measure.dirac 1 := by
    have h : X 0 =ᵐ[P] fun _ ↦ 1 := hX.zero_ae
    rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]
  rw [Kallenberg.Internal.Markov.map_eq_bind_initial (μ := fun n ↦ bienaymeKernel ν ^ n) hX.hasTransitionKernels n, h0,
    Measure.dirac_bind (Kernel.measurable _)]

omit [IsProbabilityMeasure ν] in
/-- The first generation has the offspring law. -/
theorem map_one_eq_offspring (hX : IsBienaymeProcess X ν 𝓕 P) : P.map (X 1) = ν := by
  rw [map_eq_bienaymeKernel_pow hX, pow_one, bienaymeKernel_one_eq]

omit [IsProbabilityMeasure ν] in
/-- Integrals of the `n`-th generation, for the kernel `κ^n`. -/
theorem lintegral_generation_eq (hX : IsBienaymeProcess X ν 𝓕 P) (g : ℕ → ℝ≥0∞) (n : ℕ) :
    ∫⁻ ω, g (X n ω) ∂P = ∫⁻ y, g y ∂((bienaymeKernel ν ^ n) 1) := by
  rw [← map_eq_bienaymeKernel_pow hX n,
    lintegral_map (measurable_of_countable g) (measurable_of_isBienaymeProcess hX n)]

omit [IsProbabilityMeasure ν] in
/-- The Markov property in the mean: `E g(X (k + n)) = E ∫ g d(κ^n (X k))`, for `g` with values in
`[0, ∞]`. -/
theorem lintegral_generation_add (hX : IsBienaymeProcess X ν 𝓕 P) (g : ℕ → ℝ≥0∞) (k n : ℕ) :
    ∫⁻ ω, g (X (k + n) ω) ∂P = ∫⁻ ω, ∫⁻ y, g y ∂((bienaymeKernel ν ^ n) (X k ω)) ∂P := by
  rw [lintegral_generation_eq hX, lintegral_kernel_pow_add,
    ← lintegral_generation_eq hX fun b ↦ ∫⁻ y, g y ∂((bienaymeKernel ν ^ n) b)]

omit [IsProbabilityMeasure ν] in
/-- The Markov property in the mean: `E g(X (k + n)) = E ∫ g d(κ^n (X k))`, for a real `g` such that
`g(X (k + n))` is integrable, in particular for a bounded `g`. -/
theorem integral_generation_add (hX : IsBienaymeProcess X ν 𝓕 P) {g : ℕ → ℝ} (k n : ℕ)
    (hg : Integrable (fun ω ↦ g (X (k + n) ω)) P) :
    ∫ ω, g (X (k + n) ω) ∂P = ∫ ω, ∫ y, g y ∂((bienaymeKernel ν ^ n) (X k ω)) ∂P := by
  have hm := measurable_of_isBienaymeProcess hX
  have hgm (f : ℕ → ℝ) (μ : Measure ℕ) : AEStronglyMeasurable f μ :=
    (measurable_of_countable f).aestronglyMeasurable
  have h1 : Integrable g (((bienaymeKernel ν ^ n) ∘ₖ (bienaymeKernel ν ^ k)) 1) := by
    rw [← Kernel.pow_add, add_comm n k, ← map_eq_bienaymeKernel_pow hX]
    exact (integrable_map_measure (hgm _ _) (hm _).aemeasurable).2 hg
  rw [← integral_map (f := g) (hm _).aemeasurable (hgm _ _),
    ← integral_map (f := fun b ↦ ∫ y, g y ∂((bienaymeKernel ν ^ n) b)) (hm k).aemeasurable (hgm _ _),
    map_eq_bienaymeKernel_pow hX, map_eq_bienaymeKernel_pow hX, add_comm k n, Kernel.pow_add,
    Kernel.integral_comp h1]

/-- [kallenberg2021], Lemma 13.15 (i): the generating functions `f^{(n)}(s) = E s^{X_n}` of a
Bienaymé process satisfy `f^{(k + n)} = f^{(k)} ∘ f^{(n)}` on `[0, 1]`, for all `k, n ≥ 0`. No
assumption on the offspring law is needed. -/
theorem pgf_add_eq_comp (hX : IsBienaymeProcess X ν 𝓕 P) (k n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    pgf (X (k + n)) P s = pgf (X k) P (pgf (X n) P s) := by
  have hm := measurable_of_isBienaymeProcess hX
  have h01 : pgf (X n) P s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨pgf_nonneg _ hs.1, (pgf_le_pgf (hm n) hs.1 hs.2 le_rfl).trans ?_⟩
    simp [pgf]
  rw [← ENNReal.ofReal_eq_ofReal_iff (pgf_nonneg _ hs.1) (pgf_nonneg _ h01.1),
    ofReal_pgf_eq_lintegral (hm _) hs, ofReal_pgf_eq_lintegral (hm _) h01, ofReal_pgf_eq_lintegral (hm n) hs,
    lintegral_generation_add hX (fun y ↦ ENNReal.ofReal s ^ y),
    lintegral_generation_eq hX (fun y ↦ ENNReal.ofReal s ^ y) n]
  exact lintegral_congr fun ω ↦ lintegral_pow_bienaymeKernel_pow ν _ n _

/-- One step for the mean: `E X_{n+1} = E X_n · E X_1`. -/
theorem lintegral_generation_succ (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    ∫⁻ ω, (X (n + 1) ω : ℝ≥0∞) ∂P = (∫⁻ ω, (X n ω : ℝ≥0∞) ∂P) * ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P := by
  have hm := measurable_of_isBienaymeProcess hX
  rw [lintegral_generation_add hX (fun y ↦ (y : ℝ≥0∞)), lintegral_generation_eq hX (fun y ↦ (y : ℝ≥0∞)) 1, pow_one,
    bienaymeKernel_one_eq, ← lintegral_mul_const _ (by fun_prop)]
  exact lintegral_congr fun ω ↦ lintegral_id_convPower ν _

/-- [kallenberg2021], Lemma 13.15 (ii), the mean: `E X_n = (E X_1)^n` in `[0, ∞]`, for every
`n ≥ 0`. The mean `E X_1` may be infinite. -/
theorem lintegral_eq_pow (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    ∫⁻ ω, (X n ω : ℝ≥0∞) ∂P = (∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P) ^ n := by
  induction n with
  | zero =>
    rw [lintegral_congr_ae (g := fun _ ↦ 1) (hX.zero_ae.mono fun ω hω ↦ by simp [hω])]
    simp
  | succ n ih => rw [lintegral_generation_succ hX, ih, pow_succ]

/-- One step for the second moment, written without subtraction. -/
theorem lintegral_sq_generation_succ (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    ∫⁻ ω, (X (n + 1) ω : ℝ≥0∞) ^ 2 ∂P +
        (∫⁻ ω, (X n ω : ℝ≥0∞) ∂P) * (∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P) ^ 2 =
      (∫⁻ ω, (X n ω : ℝ≥0∞) ∂P) * ∫⁻ ω, (X 1 ω : ℝ≥0∞) ^ 2 ∂P +
        (∫⁻ ω, (X n ω : ℝ≥0∞) ^ 2 ∂P) * (∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P) ^ 2 := by
  have hm := measurable_of_isBienaymeProcess hX
  have hk (g : ℕ → ℝ≥0∞) : Measurable fun ω ↦ g (X n ω) := (measurable_of_countable g).comp (hm n)
  rw [lintegral_generation_add hX (fun y ↦ (y : ℝ≥0∞) ^ 2), lintegral_generation_eq hX (fun y ↦ (y : ℝ≥0∞)) 1,
    lintegral_generation_eq hX (fun y ↦ (y : ℝ≥0∞) ^ 2) 1, pow_one, bienaymeKernel_one_eq,
    ← lintegral_mul_const _ (hk fun y ↦ (y : ℝ≥0∞)), ← lintegral_mul_const _ (hk fun y ↦ (y : ℝ≥0∞)),
    ← lintegral_mul_const _ (hk fun y ↦ (y : ℝ≥0∞) ^ 2),
    ← lintegral_add_left (hk fun y ↦ ∫⁻ z, (z : ℝ≥0∞) ^ 2 ∂(bienaymeKernel ν y)),
    ← lintegral_add_left (hk fun y ↦ (y : ℝ≥0∞) * _)]
  exact lintegral_congr fun ω ↦ lintegral_sq_convPower ν _

/-- [kallenberg2021], Lemma 13.15 (ii), the variance: let `X_1` have mean `μ` and a finite variance
`σ²`. Then every `X_n` is square integrable, and `Var(X_n)` is `n σ²` if `μ = 1` and
`σ² μ^{n-1} (μ^n - 1) / (μ - 1)` if `μ ≠ 1`. For `n = 0`, where the exponent `n - 1` is read as `0`,
both formulas give `0`. -/
theorem variance_eq (hX : IsBienaymeProcess X ν 𝓕 P) (hL2 : MemLp (fun ω ↦ (X 1 ω : ℝ)) 2 P) {μ : ℝ}
    (hμ : ∫ ω, (X 1 ω : ℝ) ∂P = μ) (n : ℕ) :
    MemLp (fun ω ↦ (X n ω : ℝ)) 2 P ∧
      (μ = 1 → Var[fun ω ↦ (X n ω : ℝ); P] = n * Var[fun ω ↦ (X 1 ω : ℝ); P]) ∧
      (μ ≠ 1 → Var[fun ω ↦ (X n ω : ℝ); P] =
        Var[fun ω ↦ (X 1 ω : ℝ); P] * μ ^ (n - 1) * ((μ ^ n - 1) / (μ - 1))) := by
  have hm := measurable_of_isBienaymeProcess hX
  have hS1 := (memLp_two_natCast_iff (P := P) (hm 1)).1.1 hL2
  have hM1 : ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top hS1 (lintegral_mono fun ω ↦ ?_)
    rw [← Nat.cast_pow]
    exact Nat.cast_le.2 (Nat.le_self_pow two_ne_zero (X 1 ω))
  have hM (k : ℕ) : ∫⁻ ω, (X k ω : ℝ≥0∞) ∂P ≠ ∞ := by
    rw [lintegral_eq_pow hX]
    exact ENNReal.pow_ne_top hM1
  have hS (k : ℕ) : ∫⁻ ω, (X k ω : ℝ≥0∞) ^ 2 ∂P ≠ ∞ := by
    induction k with
    | zero =>
      rw [lintegral_congr_ae (g := fun _ ↦ 1) (hX.zero_ae.mono fun ω hω ↦ by simp [hω])]
      simp
    | succ k ih =>
      refine ne_top_of_le_ne_top ?_ (le_self_add.trans (lintegral_sq_generation_succ hX k).le)
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (hM k) hS1, ENNReal.mul_ne_top ih (ENNReal.pow_ne_top hM1)⟩
  have hL (k : ℕ) : MemLp (fun ω ↦ (X k ω : ℝ)) 2 P := (memLp_two_natCast_iff (hm k)).1.2 (hS k)
  have hmean (k : ℕ) : ∫ ω, (X k ω : ℝ) ∂P = μ ^ k := by
    rw [(memLp_two_natCast_iff (hm k)).2.1, lintegral_eq_pow hX, ENNReal.toReal_pow,
      ← (memLp_two_natCast_iff (hm 1)).2.1, hμ]
  have hvar (k : ℕ) : Var[fun ω ↦ (X k ω : ℝ); P] = ∫ ω, (X k ω : ℝ) ^ 2 ∂P - (μ ^ k) ^ 2 := by
    rw [variance_eq_sub (hL k), hmean k]
    rfl
  have hrec (k : ℕ) : Var[fun ω ↦ (X (k + 1) ω : ℝ); P] =
      μ ^ k * Var[fun ω ↦ (X 1 ω : ℝ); P] + μ ^ 2 * Var[fun ω ↦ (X k ω : ℝ); P] := by
    have h := congrArg ENNReal.toReal (lintegral_sq_generation_succ hX k)
    rw [ENNReal.toReal_add (hS _) (ENNReal.mul_ne_top (hM k) (ENNReal.pow_ne_top hM1)),
      ENNReal.toReal_add (ENNReal.mul_ne_top (hM k) hS1) (ENNReal.mul_ne_top (hS k) (ENNReal.pow_ne_top hM1)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ← (memLp_two_natCast_iff (hm _)).2.2, ← (memLp_two_natCast_iff (hm _)).2.2,
      ← (memLp_two_natCast_iff (hm _)).2.2, ← (memLp_two_natCast_iff (hm _)).2.1,
      ← (memLp_two_natCast_iff (hm _)).2.1, hmean, hμ] at h
    rw [hvar, hvar, hvar]
    linear_combination h
  have hv0 : Var[fun ω ↦ (X 0 ω : ℝ); P] = 0 := by
    have h : ∫ ω, (X 0 ω : ℝ) ^ 2 ∂P = 1 := by
      rw [integral_congr_ae (g := fun _ ↦ 1) (hX.zero_ae.mono fun ω hω ↦ by simp [hω])]
      simp
    rw [hvar, h]
    simp
  refine ⟨hL n, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · induction n with
    | zero => rw [hv0]; simp
    | succ n ih =>
      rw [hrec, ih, h1]
      push_cast
      ring
  · have h2 : μ - 1 ≠ 0 := sub_ne_zero.2 h1
    cases n with
    | zero => rw [hv0]; simp
    | succ n =>
      rw [Nat.add_sub_cancel]
      induction n with
      | zero => simp [h2]
      | succ n ih =>
        rw [hrec, ih]
        field_simp
        ring

/-! ### 13.14 (i): extinction -/

/-- The state `0` is absorbing. -/
theorem ae_generation_succ_eq_zero (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    ∀ᵐ ω ∂P, X n ω = 0 → X (n + 1) ω = 0 := by
  have hm := measurable_of_isBienaymeProcess hX
  have hc := ((Kallenberg.Internal.Markov.hasTransitionKernels_pow_iff (bienaymeKernel ν)).1
    hX.hasTransitionKernels).2 n {0}ᶜ (measurableSet_singleton 0).compl
  have hA : MeasurableSet[𝓕 n] (X n ⁻¹' {0}) := hX.hasTransitionKernels.adapted n (measurableSet_singleton 0)
  have hB : MeasurableSet (X (n + 1) ⁻¹' {0}ᶜ) := hm (n + 1) (measurableSet_singleton 0).compl
  have h1 := setIntegral_condExp (μ := P) (𝓕.le n) ((integrable_const (1 : ℝ)).indicator hB) hA
  have h2 : ∫ ω in X n ⁻¹' {0}, (P⟦X (n + 1) ⁻¹' {0}ᶜ | 𝓕 n⟧) ω ∂P = 0 := by
    rw [setIntegral_congr_ae (𝓕.le n _ hA) (hc.mono fun ω hω _ ↦ hω)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
    have h3 : X n ω = 0 := hω
    rw [h3, bienaymeKernel_apply_eq_convPower, Measure.convPower]
    simp [measureReal_def]
  have h4 : P.real (X n ⁻¹' {0} ∩ X (n + 1) ⁻¹' {0}ᶜ) = 0 := by
    rw [← h2]
    refine Eq.trans ?_ h1.symm
    rw [setIntegral_indicator hB]
    simp
  have h5 : P (X n ⁻¹' {0} ∩ X (n + 1) ⁻¹' {0}ᶜ) = 0 := (measureReal_eq_zero_iff).1 h4
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with ω hω h6
  by_contra h7
  exact hω ⟨h6, h7⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
/-- The extinction event is measurable. -/
theorem measurableSet_extinction (hX : IsBienaymeProcess X ν 𝓕 P) :
    MeasurableSet {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} := by
  have hm := measurable_of_isBienaymeProcess hX
  simp only [nhds_discrete, tendsto_pure, eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
  exact .iUnion fun a ↦ .iInter fun b ↦ .iInter fun _ ↦ hm b (measurableSet_singleton 0)

/-- `P(X_n = 0)` converges to the extinction probability. -/
theorem tendsto_measureReal_generation_eq_zero (hX : IsBienaymeProcess X ν 𝓕 P) :
    Tendsto (fun n ↦ P.real {ω | X n ω = 0}) atTop
      (𝓝 (P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)})) := by
  have hm := measurable_of_isBienaymeProcess hX
  refine (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (measurableSet_extinction hX)
    (fun n ↦ hm n (measurableSet_singleton 0)) ?_
  filter_upwards [ae_all_iff.2 (ae_generation_succ_eq_zero hX)] with ω hω
  have hiff : Tendsto (fun n ↦ X n ω) atTop (𝓝 0) ↔ ∀ᶠ n in atTop, X n ω = 0 := by
    rw [nhds_discrete, tendsto_pure]
  change ∀ᶠ n in atTop, X n ω = 0 ↔ Tendsto (fun n ↦ X n ω) atTop (𝓝 0)
  by_cases h : ∃ N, X N ω = 0
  · obtain ⟨N, hN⟩ := h
    have h1 : ∀ᶠ n in atTop, X n ω = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      induction n, hn using Nat.le_induction with
      | base => exact hN
      | succ n _ ih => exact hω n ih
    exact h1.mono fun n hn ↦ ⟨fun _ ↦ hiff.2 h1, fun _ ↦ hn⟩
  · refine Eventually.of_forall fun n ↦ ⟨fun hn ↦ (h ⟨n, hn⟩).elim, fun ht ↦ ?_⟩
    obtain ⟨N, hN⟩ := (hiff.1 ht).exists
    exact (h ⟨N, hN⟩).elim

/-- One step for the probability of extinction before a given time:
`P(X_{n+1} = 0) = f(P(X_n = 0))`. -/
theorem measureReal_generation_succ_eq_zero (hX : IsBienaymeProcess X ν 𝓕 P) (n : ℕ) :
    P.real {ω | X (n + 1) ω = 0} = pgf (X 1) P (P.real {ω | X n ω = 0}) := by
  have hm := measurable_of_isBienaymeProcess hX
  rw [← (pgf_eq_tsum (hm (n + 1)).aemeasurable).2.1, ← (pgf_eq_tsum (hm n).aemeasurable).2.1, add_comm,
    pgf_add_eq_comp hX 1 n ⟨le_rfl, zero_le_one⟩]

/-- If `f(s) ≤ s` for some `s ∈ [0, 1]`, then the extinction probability is at most `s`. -/
theorem extinction_le_of_pgf_le (hX : IsBienaymeProcess X ν 𝓕 P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : pgf (X 1) P s ≤ s) : P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} ≤ s := by
  refine le_of_tendsto' (tendsto_measureReal_generation_eq_zero hX) fun n ↦ ?_
  induction n with
  | zero =>
    have h0 : P {ω | X 0 ω = 0} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hX.zero_ae.mono fun ω hω h1 ↦ by simp_all)
    rw [measureReal_def, h0]
    exact hs.1
  | succ n ih =>
    rw [measureReal_generation_succ_eq_zero hX]
    exact (pgf_le_pgf (measurable_of_isBienaymeProcess hX 1) measureReal_nonneg ih hs.2).trans h

/-- [kallenberg2021], Theorem 13.14 (i), first part: the extinction probability `P(X_n → 0)` is the
smallest `s ∈ [0, 1]` with `f(s) = s`, where `f(s) = E s^{X_1}`. The mean may be infinite, and no
assumption on the offspring law is needed. -/
theorem isLeast_measureReal_tendsto_zero (hX : IsBienaymeProcess X ν 𝓕 P) :
    IsLeast {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ pgf (X 1) P s = s}
      (P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)}) := by
  have hq := tendsto_measureReal_generation_eq_zero hX
  refine ⟨⟨⟨measureReal_nonneg, measureReal_le_one⟩, ?_⟩, fun s hs ↦ extinction_le_of_pgf_le hX hs.1 hs.2.le⟩
  have h1 := tendsto_pgf (P := P) (measurable_of_isBienaymeProcess hX 1)
    (fun n ↦ ⟨measureReal_nonneg, measureReal_le_one⟩) hq
  simp_rw [← measureReal_generation_succ_eq_zero hX] at h1
  exact tendsto_nhds_unique h1 (hq.comp (tendsto_add_atTop_nat 1))

/-- [kallenberg2021], Theorem 13.14 (i), second part: `X_n → 0` almost surely iff `E X_1 ≤ 1`, where
the mean is taken in `[0, ∞]`. The only offspring law to exclude is the Dirac mass at `1`, for which
`X_n = 1` for all `n`. -/
theorem ae_tendsto_zero_iff (hX : IsBienaymeProcess X ν 𝓕 P) (hν1 : ν {1} ≠ 1) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) ↔ ∫⁻ ω, (X 1 ω : ℝ≥0∞) ∂P ≤ 1 := by
  have hm := measurable_of_isBienaymeProcess hX
  have hiff : (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0)) ↔
      P.real {ω | Tendsto (fun n ↦ X n ω) atTop (𝓝 0)} = 1 := by
    rw [measureReal_def, ENNReal.toReal_eq_one_iff]
    exact mem_ae_iff_prob_eq_one (measurableSet_extinction hX)
  rw [hiff]
  constructor
  · intro h
    by_contra hlt
    obtain ⟨s, hs, hsf⟩ := exists_pgf_lt_self (hm 1) (not_le.1 hlt)
    have h1 := extinction_le_of_pgf_le hX ⟨hs.1.le, hs.2.le⟩ hsf.le
    linarith [hs.2]
  · intro h
    have hq := (isLeast_measureReal_tendsto_zero hX).1
    by_contra hne
    have h1 := ae_eq_one_of_pgf_eq_self (hm 1) h hq.1.1 (lt_of_le_of_ne hq.1.2 hne) hq.2
    refine hν1 ?_
    rw [← map_one_eq_offspring hX, Measure.map_apply (hm 1) (measurableSet_singleton 1)]
    exact (mem_ae_iff_prob_eq_one (hm 1 (measurableSet_singleton 1))).1 h1

end Process

end Kallenberg.Internal.JumpProcess
