/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results ([kallenberg2021], 6.11)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.Attraction`. -/

@[expose] public section

open Filter
open scoped RealInnerProductSpace Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- Equality in the characteristic-function norm bound forces the corresponding
circle-valued character to be constant almost everywhere. -/
theorem ae_innerProbChar_eq_of_norm_charFun_eq_one {t : E}
    (ht : ‖charFun μ t‖ = 1) :
    ∀ᵐ x ∂μ, (Real.probChar ⟪x, t⟫ : ℂ) = charFun μ t := by
  have hb : ∀ᵐ x ∂μ, ‖(Real.probChar ⟪x, t⟫ : ℂ)‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    simp
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const hb with hc | hc
  · simpa only [Filter.EventuallyEq, average_eq_integral, Function.const_apply,
      ← charFun_eq_integral_probChar] using hc
  · rw [← charFun_eq_integral_probChar, ht] at hc
    simp at hc

variable [BorelSpace E]

/-- Excluding cosets of proper closed additive subgroups implies strict decay
of the characteristic function at every nonzero frequency. -/
theorem norm_charFun_lt_one_of_closed_subgroup_coset_lt_one
    (hμ : ∀ (H : AddSubgroup E), IsClosed (H : Set E) → H ≠ ⊤ →
      ∀ a, μ {x | x - a ∈ H} < 1) {t : E} (ht : t ≠ 0) :
    ‖charFun μ t‖ < 1 := by
  by_contra hlt
  have heq : ‖charFun μ t‖ = 1 :=
    le_antisymm (norm_charFun_le_one t) (not_lt.mp hlt)
  let H : AddSubgroup E :=
    { carrier := {x | Real.probChar ⟪x, t⟫ = 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_left, AddChar.map_add_eq_mul, hx, hy, mul_one]
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [inner_neg_left, AddChar.map_neg_eq_inv, hx, inv_one] }
  have hclosed : IsClosed (H : Set E) :=
    isClosed_eq (Real.continuous_probChar.comp (continuous_id.inner continuous_const))
      continuous_const
  have hproper : H ≠ ⊤ := by
    intro htop
    have hx : (Real.pi / ‖t‖ ^ 2) • t ∈ H := by rw [htop]; trivial
    change Real.probChar ⟪(Real.pi / ‖t‖ ^ 2) • t, t⟫ = 1 at hx
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))] at hx
    exact Circle.exp_pi_ne_one hx
  have hae := ae_innerProbChar_eq_of_norm_charFun_eq_one heq
  obtain ⟨a, ha⟩ := hae.exists
  have hcoset : ∀ᵐ x ∂μ, x - a ∈ H := by
    filter_upwards [hae] with x hx
    change Real.probChar ⟪x - a, t⟫ = 1
    rw [inner_sub_left, AddChar.map_sub_eq_div, div_eq_one]
    exact Subtype.ext (hx.trans ha.symm)
  have hmass : μ {x | x - a ∈ H} = 1 :=
    (mem_ae_iff_prob_eq_one (hclosed.preimage
      (continuous_id.sub continuous_const)).measurableSet).mp hcoset
  exact (hμ H hclosed hproper a).ne hmass

variable [SecondCountableTopology E]

/-- A compact set avoiding zero has a uniform characteristic-function bound
strictly below one under the closed-subgroup non-lattice assumption. -/
theorem exists_uniform_norm_charFun_lt_one_of_closed_subgroup_coset_lt_one
    (hμ : ∀ (H : AddSubgroup E), IsClosed (H : Set E) → H ≠ ⊤ →
      ∀ a, μ {x | x - a ∈ H} < 1)
    {K : Set E} (hK : IsCompact K) (hzero : (0 : E) ∉ K) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ t ∈ K, ‖charFun μ t‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, le_rfl, zero_lt_one, by simp [h]⟩
  obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn h
    (continuous_charFun (μ := μ)).norm.continuousOn
  exact ⟨‖charFun μ t‖, norm_nonneg _,
    norm_charFun_lt_one_of_closed_subgroup_coset_lt_one hμ
      (fun heq ↦ hzero (heq ▸ ht)), hmax⟩

end MeasureTheory

namespace Real

/-- A geometric decay dominates every real power along the natural numbers. -/
theorem tendsto_natCast_rpow_mul_pow_of_nonneg_of_lt_one (p : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * r ^ n) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt p
  apply squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) p) (pow_nonneg hr n))
    _ (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr1)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr n)
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hk.le

end Real

namespace MeasureTheory

/-- On a compact set separated from zero, the integral of powers of a
non-lattice characteristic function decays faster than any real power.
The finite measure can in particular be volume restricted to that set. -/
theorem tendsto_rpow_mul_integral_norm_charFun_pow_of_closed_subgroup_coset_lt_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : ∀ (H : AddSubgroup E), IsClosed (H : Set E) → H ≠ ⊤ →
      ∀ a, μ {x | x - a ∈ H} < 1)
    {K : Set E} (hK : IsCompact K) (hzero : (0 : E) ∉ K)
    (ν : Measure E) [IsFiniteMeasure ν] (hν : ∀ᵐ t ∂ν, t ∈ K) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * ∫ t, ‖charFun μ t ^ n‖ ∂ν)
      atTop (𝓝 0) := by
  obtain ⟨r, hr, hr1, hbound⟩ :=
    exists_uniform_norm_charFun_lt_one_of_closed_subgroup_coset_lt_one hμ hK hzero
  have hi (n : ℕ) : ∫ t, ‖charFun μ t ^ n‖ ∂ν ≤ ν.real Set.univ * r ^ n := by
    calc
      _ ≤ ∫ _, r ^ n ∂ν := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _)
        filter_upwards [hν] with t ht
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound t ht) n
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hlim := (Real.tendsto_natCast_rpow_mul_pow_of_nonneg_of_lt_one p hr hr1).const_mul
    (ν.real Set.univ)
  simp only [mul_zero] at hlim
  apply squeeze_zero (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)
    (integral_nonneg fun _ ↦ norm_nonneg _)) _ hlim
  intro n
  calc
    _ ≤ (n : ℝ) ^ p * (ν.real Set.univ * r ^ n) :=
      mul_le_mul_of_nonneg_left (hi n) (Real.rpow_nonneg (Nat.cast_nonneg n) p)
    _ = _ := by ring

end MeasureTheory

namespace Complex

/-- The telescoping power estimate retains geometric decay uniformly in the
power. It avoids exponentiating a nonuniform Taylor remainder. -/
theorem norm_pow_sub_pow_le_of_norm_le {z w : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) (n : ℕ) :
    ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ (n + 1 : ℝ) * r ^ n * ‖z - w‖ := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : z ^ (n + 1 + 1) - w ^ (n + 1 + 1) =
        z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1) := by ring
    rw [hid]
    calc
      _ ≤ ‖z * (z ^ (n + 1) - w ^ (n + 1))‖ + ‖(z - w) * w ^ (n + 1)‖ :=
        norm_add_le _ _
      _ = ‖z‖ * ‖z ^ (n + 1) - w ^ (n + 1)‖ + ‖z - w‖ * ‖w‖ ^ (n + 1) := by
        rw [norm_mul, norm_mul, norm_pow]
      _ ≤ r * ((n + 1 : ℝ) * r ^ n * ‖z - w‖) + ‖z - w‖ * r ^ (n + 1) :=
        add_le_add (mul_le_mul hz ih (norm_nonneg _) hr)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _))
      _ = _ := by push_cast; ring

end Complex

namespace MeasureTheory

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]

/-- Coordinate means determine the means of all linear projections. -/
theorem integral_inner_eq_zero_of_coordinate_means
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hmean : ∀ i : Fin d, ∫ x, x i ∂μ = 0) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪x, t⟫ ∂μ = 0 := by
  have hi : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ :=
    (MemLp.of_eval_piLp hmoment).integrable (by norm_num)
  have hm : ∫ x, x ∂μ = (0 : EuclideanSpace ℝ (Fin d)) := by
    ext i
    rw [eval_integral_piLp (fun j ↦ (hmoment j).integrable (by norm_num)), hmean]
    rfl
  conv_lhs => enter [2, x]; rw [real_inner_comm t x]
  simpa only [id_eq, hm, inner_zero_right] using (integral_inner (𝕜 := ℝ) hi t)

omit [IsProbabilityMeasure μ] in
/-- Identity coordinate covariance gives the inner product as the second
mixed moment of any two linear projections. -/
theorem integral_inner_mul_inner_of_coordinate_covariances
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hcov : ∀ i j : Fin d, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)
    (s t : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪x, s⟫ * ⟪x, t⟫ ∂μ = ⟪s, t⟫ := by
  classical
  have hi (i j : Fin d) : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (s i * t j) * (x i * x j)) μ :=
    ((hmoment i).integrable_mul (hmoment j)).const_mul _
  have hprod (x : EuclideanSpace ℝ (Fin d)) :
      ⟪x, s⟫ * ⟪x, t⟫ = ∑ i, ∑ j, (s i * t j) * (x i * x j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hprod]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j), integral_const_mul, hcov]
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The Gaussian characteristic-function limit for normalized powers follows
from the one-dimensional CLT applied to unit linear projections. -/
theorem tendsto_charFun_inv_sqrt_smul_pow_of_coordinate_moments
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hmean : ∀ i : Fin d, ∫ x, x i ∂μ = 0)
    (hcov : ∀ i j : Fin d, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)
    (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ charFun μ ((Real.sqrt n)⁻¹ • t) ^ n)
      atTop (𝓝 (Complex.exp (-(‖t‖ : ℂ) ^ 2 / 2))) := by
  by_cases ht : t = 0
  · simp [ht]
  let u : EuclideanSpace ℝ (Fin d) := ‖t‖⁻¹ • t
  have htu : ‖t‖ • u = t := by
    simp [u, smul_smul, norm_ne_zero_iff.mpr ht]
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, norm_ne_zero_iff.mpr ht]
  have hm := integral_inner_eq_zero_of_coordinate_means hmoment hmean u
  have hc : ∫ x, ⟪x, u⟫ ^ 2 ∂μ = 1 := by
    simpa only [← sq, real_inner_self_eq_norm_sq, hu, one_pow] using
      integral_inner_mul_inner_of_coordinate_covariances hmoment hcov u u
  have hlim := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow
    (show AEMeasurable (fun x ↦ ⟪x, u⟫) μ from by fun_prop) hm hc ‖t‖
  apply hlim.congr
  intro n
  congr 1
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  have hit : ⟪x, t⟫ = ‖t‖ * ⟪x, u⟫ := by
    conv_lhs => rw [← htu]
    rw [inner_smul_right]
  have hin : ⟪x, (Real.sqrt n)⁻¹ • t⟫ =
      ((Real.sqrt n)⁻¹ * ‖t‖) * ⟪x, u⟫ := by
    calc
      _ = (Real.sqrt n)⁻¹ * ⟪x, t⟫ := inner_smul_right x t _
      _ = _ := by rw [hit]; ring
  simp only [hin, Complex.ofReal_mul]

end MeasureTheory

namespace Kallenberg.Internal.LimitTheorems

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

/-- The triangle function `(1 - |s| / h)₊`: the Fourier transform of the one-coordinate
smoothing factor of [kallenberg2021], Theorem 6.11, up to the factor `2 / h`. -/
noncomputable def stoneTri (h s : ℝ) : ℝ := max (1 - |s| / h) 0

/-- The triangle function is nonnegative. -/
theorem stoneTri_nonneg (h s : ℝ) : 0 ≤ stoneTri h s := le_max_right _ _

/-- The triangle function is at most one. -/
theorem stoneTri_le_one {h : ℝ} (hh : 0 < h) (s : ℝ) : stoneTri h s ≤ 1 :=
  max_le (by have := div_nonneg (abs_nonneg s) hh.le; linarith) zero_le_one

/-- The triangle function equals one at the origin. -/
theorem stoneTri_zero (h : ℝ) : stoneTri h 0 = 1 := by simp [stoneTri]

/-- The triangle function vanishes outside `(-h, h)`. -/
theorem stoneTri_eq_zero {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : h ≤ |s|) : stoneTri h s = 0 := by
  apply max_eq_right
  have : 1 ≤ |s| / h := (one_le_div hh).mpr hs
  linarith

/-- On `[0, h]` the triangle function is the decreasing ramp `1 - s / h`. -/
theorem stoneTri_of_nonneg {h : ℝ} (hh : 0 < h) {s : ℝ} (hs0 : 0 ≤ s) (hsh : s ≤ h) :
    stoneTri h s = 1 - s / h := by
  rw [stoneTri, abs_of_nonneg hs0]
  apply max_eq_left
  have : s / h ≤ 1 := (div_le_one hh).mpr hsh
  linarith

/-- The triangle function is even. -/
theorem stoneTri_neg (h s : ℝ) : stoneTri h (-s) = stoneTri h s := by simp [stoneTri]

/-- The triangle function is continuous. -/
@[local fun_prop]
theorem continuous_stoneTri (h : ℝ) : Continuous (stoneTri h) :=
  (continuous_const.sub (continuous_abs.div_const h)).max continuous_const

/-- The triangle function, as a complex function, is integrable on the line. -/
theorem integrable_stoneTri {h : ℝ} (hh : 0 < h) :
    Integrable (fun s : ℝ ↦ (stoneTri h s : ℂ)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact continuous_ofReal.comp (continuous_stoneTri h)
  · apply HasCompactSupport.intro (isCompact_Icc (a := -h) (b := h))
    intro s hs
    simp only [Set.mem_Icc, not_and_or, not_le] at hs
    rw [stoneTri_eq_zero hh, ofReal_zero]
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- The Fourier integral of a decreasing linear ramp on `[0, h]`. -/
theorem intervalIntegral_one_sub_div_mul_cexp {h : ℝ} (hh : 0 < h) {a : ℂ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..h, (1 - (u : ℂ) / h) * cexp (a * u) =
      (cexp (a * h) - 1) / (h * a ^ 2) - 1 / a := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h, HasDerivAt
      (fun u : ℝ ↦ (1 - (u : ℂ) / h) * cexp (a * u) / a + cexp (a * u) / (h * a ^ 2))
      ((1 - (u : ℂ) / h) * cexp (a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have he : HasDerivAt (fun u : ℝ ↦ cexp (a * u)) (cexp (a * u) * (a * 1)) u :=
      (h1.const_mul a).cexp
    have hl : HasDerivAt (fun u : ℝ ↦ 1 - (u : ℂ) / h) (-(1 / h)) u :=
      (h1.div_const (h : ℂ)).const_sub 1
    have := ((hl.mul he).div_const a).add (he.div_const ((h : ℂ) * a ^ 2))
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [ofReal_zero, zero_div, sub_zero, mul_zero, Complex.exp_zero, div_self hh',
    sub_self, zero_mul, zero_add, one_mul]
  field_simp
  ring

/-- The integral of the decreasing linear ramp on `[0, h]`. -/
theorem intervalIntegral_one_sub_div {h : ℝ} (hh : 0 < h) :
    ∫ u in (0 : ℝ)..h, (1 - (u : ℂ) / h) = h / 2 := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h, HasDerivAt
      (fun u : ℝ ↦ (u : ℂ) - (u : ℂ) ^ 2 / (2 * h)) (1 - (u : ℂ) / h) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    convert h1.sub ((h1.pow 2).div_const (2 * (h : ℂ))) using 1
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  push_cast
  field_simp
  ring

/-- The Fourier integral of the triangle function, with the continuous extension of the
smoothing factor at zero. -/
theorem integral_stoneTri_mul_cexp {h : ℝ} (hh : 0 < h) (z : ℝ) :
    ∫ s : ℝ, (stoneTri h s : ℂ) * cexp (-(z * s : ℂ) * I) =
      ((2 / h * (if z = 0 then h ^ 2 / 2 else (1 - Real.cos (h * z)) / z ^ 2) : ℝ) : ℂ) := by
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hcont : Continuous (fun s : ℝ ↦ (stoneTri h s : ℂ) * cexp (-(z * s : ℂ) * I)) :=
    (continuous_ofReal.comp (continuous_stoneTri h)).mul (by fun_prop)
  have hsupp : ∀ s, s ∉ Set.Ioc (-h) h →
      (stoneTri h s : ℂ) * cexp (-(z * s : ℂ) * I) = 0 := by
    intro s hs
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    rw [stoneTri_eq_zero hh, ofReal_zero, zero_mul]
    rcases hs with hs | hs
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  have hright : ∫ s in (0 : ℝ)..h, (stoneTri h s : ℂ) * cexp (-(z * s : ℂ) * I) =
      ∫ u in (0 : ℝ)..h, (1 - (u : ℂ) / h) * cexp ((-(z : ℂ) * I) * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hh.le] at hu
    simp only [stoneTri_of_nonneg hh hu.1 hu.2]
    push_cast
    ring_nf
  have hleft : ∫ s in (-h)..0, (stoneTri h s : ℂ) * cexp (-(z * s : ℂ) * I) =
      ∫ u in (0 : ℝ)..h, (1 - (u : ℂ) / h) * cexp (((z : ℂ) * I) * u) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := h)
      (fun s : ℝ ↦ (stoneTri h s : ℂ) * cexp (-(z * s : ℂ) * I))
    rw [neg_zero] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hh.le] at hu
    simp only [stoneTri_neg, stoneTri_of_nonneg hh hu.1 hu.2]
    push_cast
    ring_nf
  rw [hleft, hright]
  by_cases hz : z = 0
  · subst hz
    simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, ite_true]
    rw [intervalIntegral_one_sub_div hh]
    push_cast
    field_simp
    ring
  · have hzI : (z : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hz) I_ne_zero
    have hzI' : -(z : ℂ) * I ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr hzI
    rw [intervalIntegral_one_sub_div_mul_cexp hh hzI,
      intervalIntegral_one_sub_div_mul_cexp hh hzI']
    simp only [hz, ↓reduceIte]
    have hcos : cexp ((z : ℂ) * I * h) + cexp (-(z : ℂ) * I * h) =
        2 * Complex.cos (h * z) := by
      rw [two_cos]; congr 1 <;> congr 1 <;> ring
    have hsq : (-(z : ℂ) * I) ^ 2 = -(z : ℂ) ^ 2 := by
      rw [neg_mul, neg_sq, mul_pow, I_sq]; ring
    have hsq' : ((z : ℂ) * I) ^ 2 = -(z : ℂ) ^ 2 := by
      rw [mul_pow, I_sq]; ring
    have hz' : (z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz
    rw [hsq, hsq']
    push_cast
    rw [show cexp (-(z : ℂ) * I * h) = 2 * Complex.cos (h * z) - cexp ((z : ℂ) * I * h) by
      rw [← hcos]; ring]
    field_simp
    ring

/-- The one-dimensional centered Gaussian density as an inverse Fourier integral. -/
theorem gaussianPDFReal_eq_integral_cexp {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    (gaussianPDFReal 0 v z : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ s : ℝ, cexp (-(((v : ℝ) : ℂ) / 2) * (s : ℂ) ^ 2) * cexp (-(z * s : ℂ) * I) := by
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  have hb : 0 < (((v : ℝ) : ℂ) / 2).re := by simp; positivity
  have key := fourierIntegral_gaussian hb (-(z : ℂ))
  have hrw : (fun s : ℝ ↦ cexp (-(((v : ℝ) : ℂ) / 2) * (s : ℂ) ^ 2) *
      cexp (-(z * s : ℂ) * I)) = fun s : ℝ ↦
      cexp (I * (-(z : ℂ)) * s) * cexp (-(((v : ℝ) : ℂ) / 2) * (s : ℂ) ^ 2) := by
    funext s; rw [mul_comm]; congr 2; ring
  rw [hrw, key]
  have hpow : ((Real.pi : ℂ) / (((v : ℝ) : ℂ) / 2)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    congr 1
    field_simp
  have hexp : cexp (-(-(z : ℂ)) ^ 2 / (4 * (((v : ℝ) : ℂ) / 2))) =
      ((Real.exp (-(z - 0) ^ 2 / (2 * v)) : ℝ) : ℂ) := by
    rw [ofReal_exp]; push_cast; congr 1; ring
  have hsqrt : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / v) =
      (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    calc (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / v)
        = Real.sqrt (((2 * Real.pi)⁻¹) ^ 2) * Real.sqrt (2 * Real.pi / v) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (((2 * Real.pi)⁻¹) ^ 2 * (2 * Real.pi / v)) :=
          (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((2 * Real.pi * v)⁻¹) := by
          congr 1; field_simp
      _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := Real.sqrt_inv _
  rw [hpow, hexp, gaussianPDFReal, ← hsqrt]
  push_cast
  ring

/-- A purely imaginary exponential of a real multiple has norm one. -/
theorem norm_cexp_neg_ofReal_mul_I (r : ℝ) : ‖cexp (-(r : ℂ) * I)‖ = 1 := by
  rw [← ofReal_neg, norm_exp_ofReal_mul_I]

/-- Fubini for products of one-coordinate functions against a Euclidean character. -/
theorem integral_prod_mul_cexp_inner {d : ℕ} (f : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ t : EuclideanSpace ℝ (Fin d), (∏ i, f (t i)) * cexp (-(⟪x, t⟫ : ℂ) * I) =
      ∏ i, ∫ s : ℝ, f s * cexp (-(x i * s : ℂ) * I) := by
  have hpt : ∀ t : EuclideanSpace ℝ (Fin d), (∏ i, f (t i)) * cexp (-(⟪x, t⟫ : ℂ) * I) =
      ∏ i, (f (t i) * cexp (-(x i * t i : ℂ) * I)) := by
    intro t
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofReal_sum, ofReal_mul,
      mul_comm]
  simp_rw [hpt]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact integral_fintype_prod_volume_eq_prod (fun i s ↦ f s * cexp (-(x i * s : ℂ) * I))

/-- Products of integrable one-coordinate functions are integrable on Euclidean space. -/
theorem integrable_prod_euclidean {d : ℕ} {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ i, f (t i)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp only [Function.comp_def]
  exact Integrable.fintype_prod (f := fun _ ↦ f) (fun _ ↦ hf)

/-- The smoothing density of [kallenberg2021], Theorem 6.11, as an inverse Fourier
integral of the product triangle function. -/
theorem stoneDensity_eq_integral {d : ℕ} {h : ℝ} (hh : 0 < h) (F : ℝ → ℝ)
    (hF : ∀ x, F x = if x = 0 then h ^ 2 / 2 else (1 - Real.cos (h * x)) / x ^ 2)
    (z : EuclideanSpace ℝ (Fin d)) :
    (((Real.pi * h) ^ (-(d : ℤ)) * ∏ i, F (z i) : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) *
        ∫ t : EuclideanSpace ℝ (Fin d),
          (∏ i, (stoneTri h (t i) : ℂ)) * cexp (-(⟪z, t⟫ : ℂ) * I) := by
  rw [integral_prod_mul_cexp_inner (fun s : ℝ ↦ (stoneTri h s : ℂ)) z]
  simp_rw [integral_stoneTri_mul_cexp hh, ← hF]
  have hh0 : h ≠ 0 := hh.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : (Real.pi * h) ^ (-(d : ℤ)) = (2 * Real.pi)⁻¹ ^ d * (2 / h) ^ d := by
    rw [zpow_neg, zpow_natCast, ← mul_pow, ← inv_pow]
    congr 1
    field_simp
  rw [hc]
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The product of centered one-dimensional Gaussian densities as an inverse Fourier
integral over Euclidean space. -/
theorem prod_gaussianPDFReal_eq_integral {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((∏ i, gaussianPDFReal 0 v (x i) : ℝ) : ℂ) = (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) *
      ∫ t : EuclideanSpace ℝ (Fin d),
        ((Real.exp (-((v : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ) * cexp (-(⟪x, t⟫ : ℂ) * I) := by
  have hG : ∀ t : EuclideanSpace ℝ (Fin d), ((Real.exp (-((v : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ) =
      ∏ i, cexp (-(((v : ℝ) : ℂ) / 2) * (t i : ℂ) ^ 2) := by
    intro t
    rw [EuclideanSpace.real_norm_sq_eq, ofReal_exp, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hG]
  rw [integral_prod_mul_cexp_inner (fun s : ℝ ↦ cexp (-(((v : ℝ) : ℂ) / 2) * (s : ℂ) ^ 2)) x,
    ofReal_prod]
  simp_rw [gaussianPDFReal_eq_integral_cexp hv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ofReal_pow]

/-- Fubini: smoothing a probability measure by a density given as an inverse Fourier
integral yields the inverse Fourier integral against the characteristic function. -/
theorem integral_comp_sub_eq_integral_charFun {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℂ) (hK : Integrable K)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℂ)
    (hp : ∀ z, (p z : ℂ) = c * ∫ t, K t * cexp (-(⟪z, t⟫ : ℂ) * I))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) :
    ((∫ y, p (x - y) ∂ν : ℝ) : ℂ) =
      c * ∫ t, K t * charFun ν t * cexp (-(⟪x, t⟫ : ℂ) * I) := by
  rw [← integral_complex_ofReal]
  simp_rw [hp]
  rw [integral_const_mul]
  congr 1
  have hint : Integrable (Function.uncurry fun (y t : EuclideanSpace ℝ (Fin d)) ↦
      K t * cexp (-(⟪x - y, t⟫ : ℂ) * I)) (ν.prod volume) := by
    refine (hK.comp_snd ν).mono ?_ ?_
    · exact hK.aestronglyMeasurable.comp_snd.mul
        (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards with q
      simp only [Function.uncurry, norm_mul, norm_cexp_neg_ofReal_mul_I, mul_one, le_refl]
  rw [integral_integral_swap hint]
  congr 1
  funext t
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d), K t * cexp (-(⟪x - y, t⟫ : ℂ) * I) =
      (K t * cexp (-(⟪x, t⟫ : ℂ) * I)) * cexp ((⟪y, t⟫ : ℂ) * I) := by
    intro y
    rw [inner_sub_left, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, ← charFun_apply]
  ring

/-- Second-order Taylor bound for the imaginary exponential, uniform on the real line. -/
theorem norm_cexp_mul_I_sub_taylor_le (u : ℝ) :
    ‖cexp (u * I) - (((1 - u ^ 2 / 2 : ℝ) : ℂ) + u * I)‖ ≤ 4 * (u ^ 2 * min |u| 1) := by
  rcases le_or_gt |u| 1 with hu | hu
  · have hx : ‖(u : ℂ) * I‖ ≤ 1 := by simpa using hu
    have hb := Complex.exp_bound hx (n := 3) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 3, ((u : ℂ) * I) ^ m / (m.factorial : ℂ) =
        ((1 - u ^ 2 / 2 : ℝ) : ℂ) + u * I := by
      norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, I_sq]
      ring
    have hn : ‖(u : ℂ) * I‖ = |u| := by simp
    rw [hsum, hn] at hb
    refine hb.trans ?_
    rw [min_eq_left hu, show |u| ^ 3 = u ^ 2 * |u| by rw [← sq_abs u]; ring]
    norm_num [Nat.factorial]
    nlinarith [mul_nonneg (sq_nonneg u) (abs_nonneg u)]
  · rw [min_eq_right hu.le, mul_one]
    have habs : |1 - u ^ 2 / 2| ≤ 1 + u ^ 2 / 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    calc ‖cexp (u * I) - (((1 - u ^ 2 / 2 : ℝ) : ℂ) + u * I)‖
        ≤ ‖cexp (u * I)‖ + (‖((1 - u ^ 2 / 2 : ℝ) : ℂ)‖ + ‖(u : ℂ) * I‖) :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ = 1 + (|1 - u ^ 2 / 2| + |u|) := by
          rw [norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs]; simp
      _ ≤ 4 * u ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]

/-- Near zero, the characteristic function of a centered law with identity covariance is
dominated by a Gaussian factor. -/
theorem exists_norm_charFun_le_exp_of_coordinate_moments {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hmean : ∀ i : Fin d, ∫ x, x i ∂μ = 0)
    (hcov : ∀ i j : Fin d, ∫ x, x i * x j ∂μ = if i = j then 1 else 0) :
    ∃ ε > 0, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ ε →
      ‖charFun μ t‖ ≤ Real.exp (-(‖t‖ ^ 2 / 4)) := by
  have hL2 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x) 2 μ := MemLp.of_eval_piLp hmoment
  have hY2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  have hY1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) μ :=
    (hL2.integrable one_le_two).norm
  have hδint : ∀ r : ℝ, 0 ≤ r →
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 * min (‖y‖ * r) 1) μ := by
    intro r hr
    refine hY2.mono' ((continuous_norm.pow 2).mul
      ((continuous_norm.mul continuous_const).min continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (le_min (mul_nonneg (norm_nonneg _) hr) zero_le_one))]
    exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)
  have hlim : Tendsto (fun k : ℕ ↦ ∫ y, ‖y‖ ^ 2 * min (‖y‖ * (1 / ((k : ℝ) + 1))) 1 ∂μ)
      atTop (𝓝 0) := by
    have hF : ∀ k : ℕ, ∀ y : EuclideanSpace ℝ (Fin d),
        ‖‖y‖ ^ 2 * min (‖y‖ * (1 / ((k : ℝ) + 1))) 1‖ ≤ ‖y‖ ^ 2 := by
      intro k y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (le_min (mul_nonneg (norm_nonneg _) (by positivity)) zero_le_one))]
      exact mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)
    have hP : ∀ y : EuclideanSpace ℝ (Fin d), Tendsto
        (fun k : ℕ ↦ ‖y‖ ^ 2 * min (‖y‖ * (1 / ((k : ℝ) + 1))) 1) atTop (𝓝 0) := by
      intro y
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ((h1.const_mul ‖y‖).min (tendsto_const_nhds (x := (1 : ℝ)))).const_mul
        (‖y‖ ^ 2)
      convert h2 using 2
      rw [mul_zero, min_eq_left zero_le_one, mul_zero]
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (k : ℕ) (y : EuclideanSpace ℝ (Fin d)) ↦
        ‖y‖ ^ 2 * min (‖y‖ * (1 / ((k : ℝ) + 1))) 1)
      (f := fun _ ↦ (0 : ℝ)) (fun y ↦ ‖y‖ ^ 2)
      (fun k ↦ (hδint _ (by positivity)).aestronglyMeasurable) hY2
      (fun k ↦ Eventually.of_forall (hF k)) (Eventually.of_forall hP)
    simpa using this
  obtain ⟨k, hk⟩ := (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))).exists
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨ε, hε0, fun t ht ↦ ?_⟩
  have hu_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, t⟫) μ := by
    refine (hY1.mul_const ‖t‖).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm y t
  have hu2_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, t⟫ ^ 2) μ := by
    refine (hY2.mul_const (‖t‖ ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y t) 2
  have hmean_t : ∫ y, ⟪y, t⟫ ∂μ = 0 := integral_inner_eq_zero_of_coordinate_means hmoment hmean t
  have hvar_t : ∫ y, ⟪y, t⟫ ^ 2 ∂μ = ‖t‖ ^ 2 := by
    have := integral_inner_mul_inner_of_coordinate_covariances hmoment hcov t t
    simpa [sq, real_inner_self_eq_norm_sq] using this
  have hid : charFun μ t - ((1 - ‖t‖ ^ 2 / 2 : ℝ) : ℂ) =
      ∫ y, (cexp (⟪y, t⟫ * I) - (((1 - ⟪y, t⟫ ^ 2 / 2 : ℝ) : ℂ) + (⟪y, t⟫ : ℂ) * I)) ∂μ := by
    have hc1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪y, t⟫ * I)) μ :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun y ↦ (norm_exp_ofReal_mul_I _).le)
    have hr : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 - ⟪y, t⟫ ^ 2 / 2) μ :=
      (integrable_const 1).sub (hu2_int.div_const 2)
    have hp1 : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) ↦ ((1 - ⟪y, t⟫ ^ 2 / 2 : ℝ) : ℂ)) μ := hr.ofReal
    have hp2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (⟪y, t⟫ : ℂ) * I) μ :=
      hu_int.ofReal.mul_const I
    have hp12 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ((1 - ⟪y, t⟫ ^ 2 / 2 : ℝ) : ℂ) + (⟪y, t⟫ : ℂ) * I) μ := hp1.add hp2
    rw [integral_sub hc1 hp12, integral_add hp1 hp2, ← charFun_apply,
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hmean_t,
      integral_sub (integrable_const 1) (hu2_int.div_const 2), integral_div, hvar_t]
    simp
  have hbound : ‖charFun μ t - ((1 - ‖t‖ ^ 2 / 2 : ℝ) : ℂ)‖ ≤ ‖t‖ ^ 2 / 4 := by
    rw [hid]
    calc ‖∫ y, (cexp (⟪y, t⟫ * I) - (((1 - ⟪y, t⟫ ^ 2 / 2 : ℝ) : ℂ) + (⟪y, t⟫ : ℂ) * I)) ∂μ‖
        ≤ ∫ y, 4 * ‖t‖ ^ 2 * (‖y‖ ^ 2 * min (‖y‖ * ε) 1) ∂μ := by
          refine norm_integral_le_of_norm_le ((hδint ε hε0.le).const_mul _)
            (Eventually.of_forall fun y ↦ ?_)
          refine (norm_cexp_mul_I_sub_taylor_le _).trans ?_
          have hu : |⟪y, t⟫| ≤ ‖y‖ * ‖t‖ := abs_real_inner_le_norm y t
          have h1 : ⟪y, t⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖t‖ ^ 2 := by
            rw [← mul_pow, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hu 2
          have h2 : min |⟪y, t⟫| 1 ≤ min (‖y‖ * ε) 1 :=
            min_le_min_right _ (hu.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg y)))
          have h3 : 0 ≤ min |⟪y, t⟫| 1 := le_min (abs_nonneg _) zero_le_one
          calc 4 * (⟪y, t⟫ ^ 2 * min |⟪y, t⟫| 1)
              ≤ 4 * ((‖y‖ ^ 2 * ‖t‖ ^ 2) * min (‖y‖ * ε) 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3 (by positivity)) (by norm_num)
            _ = 4 * ‖t‖ ^ 2 * (‖y‖ ^ 2 * min (‖y‖ * ε) 1) := by ring
      _ = 4 * ‖t‖ ^ 2 * ∫ y, ‖y‖ ^ 2 * min (‖y‖ * ε) 1 ∂μ := integral_const_mul _ _
      _ ≤ 4 * ‖t‖ ^ 2 * (1 / 16) := by gcongr
      _ = ‖t‖ ^ 2 / 4 := by ring
  have h1t : 0 ≤ 1 - ‖t‖ ^ 2 / 2 := by
    have : ‖t‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg t) (ht.trans hε1)
    linarith
  calc ‖charFun μ t‖
      ≤ ‖((1 - ‖t‖ ^ 2 / 2 : ℝ) : ℂ)‖ + ‖charFun μ t - ((1 - ‖t‖ ^ 2 / 2 : ℝ) : ℂ)‖ :=
        norm_le_insert' _ _
    _ ≤ (1 - ‖t‖ ^ 2 / 2) + ‖t‖ ^ 2 / 4 := by
        rw [norm_real, Real.norm_of_nonneg h1t]
        exact add_le_add le_rfl hbound
    _ = -(‖t‖ ^ 2 / 4) + 1 := by ring
    _ ≤ Real.exp (-(‖t‖ ^ 2 / 4)) := Real.add_one_le_exp _

/-- Scaling identity: `n ‖n^(-1/2) s‖² = ‖s‖²` for `n ≥ 1`. -/
theorem natCast_mul_norm_inv_sqrt_smul_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) (s : E) :
    (n : ℝ) * ‖(Real.sqrt n)⁻¹ • s‖ ^ 2 = ‖s‖ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hn'.le]
  field_simp

/-- Gaussian functions are integrable on Euclidean space. -/
theorem integrable_exp_neg_mul_sq_norm_euclidean {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(b * ‖t‖ ^ 2))) := by
  apply Integrable.of_integral_ne_zero
  have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb
  simp only [neg_mul] at this
  rw [this]
  positivity

/-- The Gaussian factor `exp (-n ‖t‖² / 2)`, as a complex function, is integrable for `n ≥ 1`. -/
theorem integrable_ofReal_exp_neg_natCast_mul_sq_norm {d n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := (integrable_exp_neg_mul_sq_norm_euclidean (d := d)
    (by positivity : (0 : ℝ) < n / 2)).ofReal (𝕜 := ℂ)
  refine this.congr (Eventually.of_forall fun t ↦ ?_)
  simp only
  congr 3
  ring

/-- Near zero, after the scaling `t = n^(-1/2) s`, the smoothed characteristic-function
powers converge in `L¹` to the Gaussian (dominated convergence). -/
theorem tendsto_integral_norm_indicator_ball_sub_gaussian_scaled {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hmean : ∀ i : Fin d, ∫ x, x i ∂μ = 0)
    (hcov : ∀ i j : Fin d, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)
    (T : EuclideanSpace ℝ (Fin d) → ℂ) (hTc : Continuous T) (hT0 : T 0 = 1)
    (hT1 : ∀ t, ‖T t‖ ≤ 1) {ε : ℝ} (hε : 0 < ε)
    (hφ : ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ ε →
      ‖charFun μ t‖ ≤ Real.exp (-(‖t‖ ^ 2 / 4))) :
    Tendsto (fun n : ℕ ↦ ∫ s : EuclideanSpace ℝ (Fin d),
      ‖(Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) ((Real.sqrt n)⁻¹ • s) -
        ((Real.exp (-((n : ℝ) * ‖(Real.sqrt n)⁻¹ • s‖ ^ 2 / 2)) : ℝ) : ℂ)‖) atTop (𝓝 0) := by
  have hφc : Continuous (charFun μ) := continuous_charFun
  have hint : Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 4 * ‖s‖ ^ 2)) + Real.exp (-(1 / 2 * ‖s‖ ^ 2))) :=
    (integrable_exp_neg_mul_sq_norm_euclidean (by norm_num)).add
      (integrable_exp_neg_mul_sq_norm_euclidean (by norm_num))
  have key : Tendsto (fun n : ℕ ↦ ∫ s : EuclideanSpace ℝ (Fin d),
      ‖(Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) ((Real.sqrt n)⁻¹ • s) -
        ((Real.exp (-((n : ℝ) * ‖(Real.sqrt n)⁻¹ • s‖ ^ 2 / 2)) : ℝ) : ℂ)‖) atTop
      (𝓝 (∫ _s : EuclideanSpace ℝ (Fin d), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint ?_
    · refine Eventually.of_forall fun n ↦ ?_
      have h1 : Measurable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε).indicator
          (fun t ↦ T t * charFun μ t ^ n)) :=
        (hTc.mul (hφc.pow n)).measurable.indicator measurableSet_ball
      have h2 : Measurable (fun s : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt n)⁻¹ • s) :=
        (continuous_const_smul _).measurable
      have h3 : Continuous (fun s : EuclideanSpace ℝ (Fin d) ↦
          ((Real.exp (-((n : ℝ) * ‖(Real.sqrt n)⁻¹ • s‖ ^ 2 / 2)) : ℝ) : ℂ)) := by fun_prop
      exact ((h1.comp h2).sub h3.measurable).norm.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with n hn
      refine Eventually.of_forall fun s ↦ ?_
      have hscal := natCast_mul_norm_inv_sqrt_smul_sq hn s
      rw [norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · by_cases htB : (Real.sqrt n)⁻¹ • s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε
        · rw [Set.indicator_of_mem htB, norm_mul, norm_pow]
          have hφt := hφ _ (le_of_lt (mem_ball_zero_iff.mp htB))
          calc ‖T ((Real.sqrt n)⁻¹ • s)‖ * ‖charFun μ ((Real.sqrt n)⁻¹ • s)‖ ^ n
              ≤ 1 * Real.exp (-(‖(Real.sqrt n)⁻¹ • s‖ ^ 2 / 4)) ^ n :=
                mul_le_mul (hT1 _) (pow_le_pow_left₀ (norm_nonneg _) hφt n) (by positivity)
                  zero_le_one
            _ = Real.exp (-(1 / 4 * ‖s‖ ^ 2)) := by
                rw [one_mul, ← Real.exp_nat_mul, ← hscal]; congr 1; ring
        · rw [Set.indicator_of_notMem htB, norm_zero]; positivity
      · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← hscal]
        exact le_of_eq (by congr 1; ring)
    · refine Eventually.of_forall fun s ↦ ?_
      have hsq : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have ht0 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • s) atTop (𝓝 0) := by
        simpa using hsq.smul_const s
      have hTlim : Tendsto (fun n : ℕ ↦ T ((Real.sqrt n)⁻¹ • s)) atTop (𝓝 1) := by
        rw [← hT0]; exact (hTc.tendsto 0).comp ht0
      have hφlim := tendsto_charFun_inv_sqrt_smul_pow_of_coordinate_moments hmoment hmean hcov s
      have hmain : Tendsto (fun n : ℕ ↦
          T ((Real.sqrt n)⁻¹ • s) * charFun μ ((Real.sqrt n)⁻¹ • s) ^ n -
            ((Real.exp (-(‖s‖ ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (hTlim.mul hφlim).sub_const ((Real.exp (-(‖s‖ ^ 2 / 2)) : ℝ) : ℂ)
        convert this using 2
        rw [one_mul, ofReal_exp, eq_comm, sub_eq_zero]
        congr 1
        push_cast
        ring
      have hev : ∀ᶠ n : ℕ in atTop,
          T ((Real.sqrt n)⁻¹ • s) * charFun μ ((Real.sqrt n)⁻¹ • s) ^ n -
            ((Real.exp (-(‖s‖ ^ 2 / 2)) : ℝ) : ℂ) =
          (Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) ((Real.sqrt n)⁻¹ • s) -
            ((Real.exp (-((n : ℝ) * ‖(Real.sqrt n)⁻¹ • s‖ ^ 2 / 2)) : ℝ) : ℂ) := by
        filter_upwards [ht0.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)),
          eventually_ge_atTop 1] with n hnB hn
        rw [Set.indicator_of_mem (show (Real.sqrt n)⁻¹ • s ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε from hnB),
          natCast_mul_norm_inv_sqrt_smul_sq hn s]
      have := (hmain.congr' hev).norm
      rw [norm_zero] at this
      exact this
  rwa [integral_zero] at key

/-- The Fourier-side local limit estimate: for a non-lattice centered law with identity
covariance and a continuous cutoff `T` with `T 0 = 1`, `|T| ≤ 1` and bounded support,
`n^(d/2) ∫ |T φⁿ - exp (-n |t|² / 2)| dt → 0`. -/
theorem tendsto_rpow_mul_integral_norm_sub_gaussian {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hnonlat : ∀ (H : AddSubgroup (EuclideanSpace ℝ (Fin d))),
      IsClosed (H : Set (EuclideanSpace ℝ (Fin d))) → H ≠ ⊤ → ∀ a, μ {x | x - a ∈ H} < 1)
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hmean : ∀ i : Fin d, ∫ x, x i ∂μ = 0)
    (hcov : ∀ i j : Fin d, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)
    (T : EuclideanSpace ℝ (Fin d) → ℂ) (hTc : Continuous T) (hT0 : T 0 = 1)
    (hT1 : ∀ t, ‖T t‖ ≤ 1) {R : ℝ} (hTR : ∀ t, R < ‖t‖ → T t = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) / 2) *
      ∫ t, ‖T t * charFun μ t ^ n - ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖)
      atTop (𝓝 0) := by
  obtain ⟨ε, hε, hφ⟩ := exists_norm_charFun_le_exp_of_coordinate_moments hmoment hmean hcov
  have hA := tendsto_integral_norm_indicator_ball_sub_gaussian_scaled hmoment hmean hcov T hTc
    hT0 hT1 hε hφ
  have hKc : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 ε) :=
    (isCompact_closedBall 0 R).diff Metric.isOpen_ball
  have hKm : MeasurableSet
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 ε) :=
    measurableSet_closedBall.diff measurableSet_ball
  have hK0 : (0 : EuclideanSpace ℝ (Fin d)) ∉
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 ε :=
    fun h ↦ h.2 (Metric.mem_ball_self hε)
  have : IsFiniteMeasure (volume.restrict
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 ε)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  have hC := tendsto_rpow_mul_integral_norm_charFun_pow_of_closed_subgroup_coset_lt_one
    hnonlat hKc hK0 (volume.restrict
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 ε))
    (ae_restrict_mem hKm) ((d : ℝ) / 2)
  have hsum := hA.add hC
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hφc : Continuous (charFun μ) := continuous_charFun
  have hpow : Real.sqrt (n : ℝ) ^ d = (n : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have hscale : ∫ s : EuclideanSpace ℝ (Fin d),
      ‖(Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) ((Real.sqrt n)⁻¹ • s) -
        ((Real.exp (-((n : ℝ) * ‖(Real.sqrt n)⁻¹ • s‖ ^ 2 / 2)) : ℝ) : ℂ)‖ =
      (n : ℝ) ^ ((d : ℝ) / 2) * ∫ t : EuclideanSpace ℝ (Fin d),
        ‖(Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) t -
          ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖ := by
    have := Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun t ↦ ‖(Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) t -
        ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖) (Real.sqrt_nonneg (n : ℝ))
    rw [finrank_euclideanSpace_fin, smul_eq_mul, hpow] at this
    exact this
  have hGint := integrable_ofReal_exp_neg_natCast_mul_sq_norm (d := d) hn
  have hIint : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε).indicator
      (fun t ↦ T t * charFun μ t ^ n)) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact ((hTc.mul (hφc.pow n)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ε)).mono_set Metric.ball_subset_closedBall
  have hfint : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ‖(Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) t -
        ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖) := (hIint.sub hGint).norm
  have hKint : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \
      Metric.ball 0 ε).indicator (fun t ↦ ‖charFun μ t ^ n‖)) := by
    rw [integrable_indicator_iff hKm]
    exact (hφc.pow n).norm.continuousOn.integrableOn_compact hKc
  have hpt : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖T t * charFun μ t ^ n - ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      ‖(Metric.ball 0 ε).indicator (fun t ↦ T t * charFun μ t ^ n) t -
          ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖ +
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 ε).indicator
          (fun t ↦ ‖charFun μ t ^ n‖) t := by
    intro t
    by_cases htB : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε
    · rw [Set.indicator_of_mem htB]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
    · rw [Set.indicator_of_notMem htB, zero_sub, norm_neg]
      have hle : ‖T t * charFun μ t ^ n‖ ≤
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.ball 0 ε).indicator
            (fun t ↦ ‖charFun μ t ^ n‖) t := by
        by_cases htR : R < ‖t‖
        · rw [hTR t htR, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
        · have htK : t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R \
              Metric.ball 0 ε := ⟨mem_closedBall_zero_iff.mpr (not_lt.mp htR), htB⟩
          rw [Set.indicator_of_mem htK, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hT1 t)
      have := norm_sub_le (T t * charFun μ t ^ n)
        ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)
      linarith
  rw [hscale, ← integral_indicator hKm, ← mul_add, ← integral_add hfint hKint]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact integral_mono_of_nonneg (Eventually.of_forall fun t ↦ norm_nonneg _)
    (hfint.add hKint) (Eventually.of_forall hpt)

/-- [kallenberg2021], Theorem 6.11, in Fourier form: for any probability measures `ν n`
with characteristic functions `φⁿ` and the smoothing density written through its factor,
the smoothed densities approach the Gaussian densities at rate `o(n^(-d/2))` uniformly. -/
theorem stone_local_limit_of_charFun {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ]
    (hnonlat : ∀ (H : AddSubgroup (EuclideanSpace ℝ (Fin d))),
      IsClosed (H : Set (EuclideanSpace ℝ (Fin d))) → H ≠ ⊤ → ∀ a, μ {x | x - a ∈ H} < 1)
    (hmoment : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ)
    (hmean : ∀ i : Fin d, ∫ x, x i ∂μ = 0)
    (hcov : ∀ i j : Fin d, ∫ x, x i * x j ∂μ = if i = j then 1 else 0)
    {h : ℝ} (hh : 0 < h) (F : ℝ → ℝ)
    (hF : ∀ x, F x = if x = 0 then h ^ 2 / 2 else (1 - Real.cos (h * x)) / x ^ 2)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (hp : ∀ z, p z = (Real.pi * h) ^ (-(d : ℤ)) * ∏ i, F (z i))
    (ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))) (hν : ∀ n, IsProbabilityMeasure (ν n))
    (hνchar : ∀ n t, charFun (ν n) t = charFun μ t ^ n) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ ((d : ℝ) / 2)) *
      ⨆ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
        |(∫ y, p (x - y) ∂(ν n)) - ∏ i, gaussianPDFReal 0 (n : ℝ≥0) (x i)|) atTop (𝓝 0) := by
  have hTc : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ i, (stoneTri h (t i) : ℂ)) :=
    continuous_finsetProd _ fun i _ ↦ continuous_ofReal.comp
      ((continuous_stoneTri h).comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))
  have hT0 : (fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ i, (stoneTri h (t i) : ℂ)) 0 = 1 := by
    simp [stoneTri_zero]
  have hT1 : ∀ t : EuclideanSpace ℝ (Fin d), ‖∏ i, (stoneTri h (t i) : ℂ)‖ ≤ 1 := by
    intro t
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    rw [norm_real, Real.norm_of_nonneg (stoneTri_nonneg _ _)]
    exact stoneTri_le_one hh _
  have hTR : ∀ t : EuclideanSpace ℝ (Fin d), Real.sqrt (∑ _i : Fin d, h ^ 2) < ‖t‖ →
      ∏ i, (stoneTri h (t i) : ℂ) = 0 := by
    intro t ht
    by_contra hne
    have hall : ∀ i, |t i| < h := by
      intro i
      by_contra hi
      apply hne
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [stoneTri_eq_zero hh (not_lt.mp hi), ofReal_zero])
    have : ‖t‖ ≤ Real.sqrt (∑ _i : Fin d, h ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hall i).le 2)
    linarith
  have hTint : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ ∏ i, (stoneTri h (t i) : ℂ)) :=
    integrable_prod_euclidean (integrable_stoneTri hh)
  have hpF : ∀ z, (p z : ℂ) = (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) *
      ∫ t, (∏ i, (stoneTri h (t i) : ℂ)) * cexp (-(⟪z, t⟫ : ℂ) * I) := fun z ↦ by
    rw [hp z]; exact stoneDensity_eq_integral hh F hF z
  have hJ := tendsto_rpow_mul_integral_norm_sub_gaussian hnonlat hmoment hmean hcov _ hTc hT0
    hT1 hTR
  have hbound : ∀ n : ℕ, 1 ≤ n → ∀ x : EuclideanSpace ℝ (Fin d),
      |(∫ y, p (x - y) ∂(ν n)) - ∏ i, gaussianPDFReal 0 (n : ℝ≥0) (x i)| ≤
        (2 * Real.pi)⁻¹ ^ d * ∫ t, ‖(∏ i, (stoneTri h (t i) : ℂ)) * charFun μ t ^ n -
          ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖ := by
    intro n hn x
    have := hν n
    have hv : ((n : ℝ≥0)) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    have hA := integral_comp_sub_eq_integral_charFun _ hTint p _ hpF (ν n) x
    have hB := prod_gaussianPDFReal_eq_integral hv x
    simp only [NNReal.coe_natCast] at hB
    have hI1 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        (∏ i, (stoneTri h (t i) : ℂ)) * charFun (ν n) t * cexp (-(⟪x, t⟫ : ℂ) * I)) := by
      refine hTint.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_mul, norm_cexp_neg_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one t)
    have hI2 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ) * cexp (-(⟪x, t⟫ : ℂ) * I)) := by
      refine (integrable_ofReal_exp_neg_natCast_mul_sq_norm (d := d) hn).norm.mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_cexp_neg_ofReal_mul_I, mul_one]
    rw [← Real.norm_eq_abs, ← norm_real, ofReal_sub, hA, hB, ← mul_sub,
      ← integral_sub hI1 hI2, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext t
    rw [hνchar n t, ← sub_mul, norm_mul, norm_cexp_neg_ofReal_mul_I, mul_one]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d *
      ((n : ℝ) ^ ((d : ℝ) / 2) * ∫ t, ‖(∏ i, (stoneTri h (t i) : ℂ)) * charFun μ t ^ n -
        ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hJ.const_mul ((2 * Real.pi)⁻¹ ^ d))
    rwa [mul_zero, ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc ENNReal.ofReal ((n : ℝ) ^ ((d : ℝ) / 2)) * ⨆ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal |(∫ y, p (x - y) ∂(ν n)) - ∏ i, gaussianPDFReal 0 (n : ℝ≥0) (x i)|
      ≤ ENNReal.ofReal ((n : ℝ) ^ ((d : ℝ) / 2)) * ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d *
          ∫ t, ‖(∏ i, (stoneTri h (t i) : ℂ)) * charFun μ t ^ n -
            ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖) := by
        gcongr
        exact iSup_le fun x ↦ ENNReal.ofReal_le_ofReal (hbound n hn x)
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d *
          ((n : ℝ) ^ ((d : ℝ) / 2) * ∫ t, ‖(∏ i, (stoneTri h (t i) : ℂ)) * charFun μ t ^ n -
            ((Real.exp (-((n : ℝ) * ‖t‖ ^ 2 / 2)) : ℝ) : ℂ)‖)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end Kallenberg.Internal.LimitTheorems
