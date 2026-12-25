/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Auxiliary results ([kallenberg2021], Theorem 7.7, sufficiency)

The Lévy–Khinchin exponent written with the truncated characteristics at a radius `h` and a Taylor
remainder, and convergence of exponents under the conditions of Theorem 7.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg
open scoped Topology ENNReal NNReal RealInnerProductSpace

set_option linter.style.longFile 3200

namespace Kallenberg.Internal.InfinitelyDivisible

variable {d : ℕ}

/-- The Taylor remainder of `exp (i ⟨u, x⟩)`: of order two inside the ball of radius `h`, and of
order zero outside. -/
noncomputable def levyRemainder (h : ℝ) (u x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  cexp (⟪u, x⟫ * I) - 1 -
    {x | ‖x‖ ≤ h}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I - (⟪u, x⟫ : ℂ) ^ 2 / 2) x

/-! ### Elementary bounds and integrability -/

/-- `enorm` agrees with `ENNReal.ofReal` of the norm. -/
private lemma enorm_eq_ofReal_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [enorm_eq_nnnorm]
  simp only [ENNReal.ofReal]
  congr 1
  exact NNReal.coe_inj.mp (by simp)

/-- A Lévy measure integrates `‖x‖² ∧ 1`. -/
private lemma integrable_min_norm_sq_of_isLevyMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} (hν : ν.IsLevyMeasure) :
    Integrable (fun x ↦ min (‖x‖ ^ 2) 1) ν := by
  have hlin : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂ν < ∞ := by
    refine lt_of_le_of_lt ?_ hν.lintegral_lt_top
    refine lintegral_mono fun x ↦ ?_
    have h1 : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
      rw [enorm_eq_ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
    have h2 : ENNReal.ofReal (min (‖x‖ ^ 2) 1) =
        min (ENNReal.ofReal (‖x‖ ^ 2)) 1 := by
      rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
    rw [h2, h1]
  refine ⟨?_, ?_⟩
  · exact (Continuous.min (by fun_prop) continuous_const).aestronglyMeasurable
  · have hnorm : ∀ x : E, ‖min (‖x‖ ^ 2) 1‖ₑ = ENNReal.ofReal (min (‖x‖ ^ 2) 1) := by
      intro x
      rw [enorm_eq_ofReal_norm]
      have h := le_min (sq_nonneg ‖x‖) zero_le_one
      simp only [Real.norm_eq_abs, abs_of_nonneg h]
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [hnorm]
    exact hlin

/-- The inner product on `EuclideanSpace ℝ (Fin d)` is the sum of coordinate products. -/
private lemma inner_eq_sum {E : Type*} [Fintype E] (u x : EuclideanSpace ℝ E) :
    ⟪u, x⟫ = ∑ i, u i * x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- The square of the inner product expands as a double coordinate sum. -/
private lemma inner_sq_eq_double_sum (u x : EuclideanSpace ℝ (Fin d)) :
    ⟪u, x⟫ ^ 2 = ∑ i, ∑ j, u i * x i * x j * u j := by
  rw [inner_eq_sum, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `|θ| ≤ 1`, the third-order exponential Taylor remainder is bounded by `|θ|³`. -/
private lemma norm_exp_taylor3_le (θ : ℝ) (hθ : |θ| ≤ 1) :
    ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I - ((θ : ℂ) * I) ^ 2 / 2‖ ≤ |θ| ^ 3 := by
  have hz : ‖((θ : ℂ) * I)‖ ≤ 1 := by
    simpa [Complex.norm_I, Complex.norm_real] using hθ
  have hb := Complex.exp_bound hz (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, (((θ : ℂ) * I) ^ m / (m.factorial : ℂ))) =
      1 + (θ : ℂ) * I + ((θ : ℂ) * I) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hcalc : ‖((θ : ℂ) * I)‖ ^ 3 *
      (((Nat.succ 3 : ℕ) : ℝ) * (((Nat.factorial 3 : ℕ) : ℝ) * 3)⁻¹) ≤ |θ| ^ 3 := by
    have hnorm : ‖((θ : ℂ) * I)‖ = |θ| := by simp [Complex.norm_I, Complex.norm_real]
    rw [hnorm]
    have hcoef : (((Nat.succ 3 : ℕ) : ℝ) * (((Nat.factorial 3 : ℕ) : ℝ) * 3)⁻¹) ≤ 1 := by
      norm_num [Nat.factorial]
    nlinarith [pow_nonneg (abs_nonneg θ) 3]
  calc
    ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I - ((θ : ℂ) * I) ^ 2 / 2‖
        = ‖cexp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I + ((θ : ℂ) * I) ^ 2 / 2)‖ := by ring_nf
    _ ≤ |θ| ^ 3 := hb.trans hcalc

/-- A global quadratic bound for the third-order exponential Taylor remainder. -/
private lemma norm_exp_taylor3_le_quad (θ : ℝ) :
    ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I - ((θ : ℂ) * I) ^ 2 / 2‖ ≤ 4 * θ ^ 2 := by
  rcases le_or_gt |θ| 1 with hθ | hθ
  · have h1 := norm_exp_taylor3_le θ hθ
    have h2 : |θ| ^ 3 ≤ θ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg θ, abs_le.mp hθ |>.2]
    nlinarith
  · have hnorm : ‖((θ : ℂ) * I)‖ = |θ| := by simp [Complex.norm_I, Complex.norm_real]
    have htri : ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I - ((θ : ℂ) * I) ^ 2 / 2‖ ≤
        ‖cexp ((θ : ℂ) * I)‖ + 1 + ‖((θ : ℂ) * I)‖ + ‖((θ : ℂ) * I) ^ 2 / 2‖ := by
      have h1 : ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I - ((θ : ℂ) * I) ^ 2 / 2‖ ≤
          ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ + ‖((θ : ℂ) * I) ^ 2 / 2‖ := norm_sub_le _ _
      have h2 : ‖cexp ((θ : ℂ) * I) - 1 - (θ : ℂ) * I‖ ≤
          ‖cexp ((θ : ℂ) * I) - 1‖ + ‖(θ : ℂ) * I‖ := norm_sub_le _ _
      have h3 : ‖cexp ((θ : ℂ) * I) - 1‖ ≤ ‖cexp ((θ : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      rw [norm_one] at h3
      linarith
    have hcoef : ‖cexp ((θ : ℂ) * I)‖ = 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    have hsq : ‖((θ : ℂ) * I) ^ 2 / 2‖ = θ ^ 2 / 2 := by
      rw [norm_div, norm_pow, hnorm]
      have hsqabs : |θ| ^ 2 = θ ^ 2 := sq_abs θ
      rw [hsqabs]
      norm_num
    rw [hcoef, hnorm, hsq] at htri
    have h1 : (1 : ℝ) ≤ θ ^ 2 := by
      have : 1 < |θ| := hθ
      rw [← sq_abs]
      nlinarith [abs_nonneg θ]
    have h2 : |θ| ≤ θ ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg θ]
    have h3 : θ ^ 2 / 2 ≤ 2 * θ ^ 2 := by nlinarith [sq_nonneg θ]
    nlinarith

/-- The remainder inside the ball is bounded by a quadratic majorant. -/
private lemma levyRemainder_eq_exp_taylor3 (h : ℝ) (u x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ ≤ h) :
    levyRemainder h u x =
      cexp ((⟪u, x⟫ : ℂ) * I) - 1 - (⟪u, x⟫ : ℂ) * I - ((⟪u, x⟫ : ℂ) * I) ^ 2 / 2 := by
  unfold levyRemainder
  rw [Set.indicator_of_mem (show x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from hx)]
  have hsq : ((⟪u, x⟫ : ℂ) * I) ^ 2 = -((⟪u, x⟫ : ℂ) ^ 2) := by
    rw [mul_pow, I_sq]; ring
  rw [hsq]; ring

/-- The exponential Taylor remainder of order three behaves cubically near the origin. -/
private lemma norm_levyRemainder_le_cubic (h : ℝ) (u x : EuclideanSpace ℝ (Fin d))
    (hx : ‖x‖ ≤ h) (hu : ‖u‖ * ‖x‖ ≤ 1) :
    ‖levyRemainder h u x‖ ≤ ‖u‖ ^ 3 * ‖x‖ ^ 3 := by
  rw [levyRemainder_eq_exp_taylor3 h u x hx]
  have hinner : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
  have hθ : |⟪u, x⟫| ≤ 1 := hinner.trans hu
  refine (norm_exp_taylor3_le ⟪u, x⟫ hθ).trans ?_
  have hpow : |⟪u, x⟫| ^ 3 ≤ (‖u‖ * ‖x‖) ^ 3 := by
    exact pow_le_pow_left₀ (abs_nonneg _) hinner 3
  simpa [mul_pow] using hpow

/-- Global quadratic bound for the Lévy remainder by `‖x‖² ∧ 1`. -/
private lemma norm_levyRemainder_le (h : ℝ) (hh : 0 < h) (u x : EuclideanSpace ℝ (Fin d)) :
    ‖levyRemainder h u x‖ ≤
      max (4 * ‖u‖ ^ 2 * max 1 (h ^ 2)) (2 / min (h ^ 2) 1) * min (‖x‖ ^ 2) 1 := by
  set K := max (4 * ‖u‖ ^ 2 * max 1 (h ^ 2)) (2 / min (h ^ 2) 1)
  have hK : 0 ≤ K := by
    apply le_max_of_le_left
    positivity
  by_cases hxh : ‖x‖ ≤ h
  · rw [levyRemainder_eq_exp_taylor3 h u x hxh]
    have hθ : ‖cexp ((⟪u, x⟫ : ℂ) * I) - 1 - (⟪u, x⟫ : ℂ) * I -
        ((⟪u, x⟫ : ℂ) * I) ^ 2 / 2‖ ≤ 4 * ⟪u, x⟫ ^ 2 :=
      norm_exp_taylor3_le_quad ⟪u, x⟫
    have hinner : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    have hsq : ⟪u, x⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg ⟪u, x⟫) hinner 2
      simpa [sq_abs, mul_pow] using this
    have hbound : 4 * ⟪u, x⟫ ^ 2 ≤ 4 * ‖u‖ ^ 2 * max 1 (h ^ 2) * min (‖x‖ ^ 2) 1 := by
      by_cases hx1 : ‖x‖ ≤ 1
      · have hmin : min (‖x‖ ^ 2) 1 = ‖x‖ ^ 2 := min_eq_left (pow_le_one₀ (norm_nonneg x) hx1)
        have hmax : (1 : ℝ) ≤ max 1 (h ^ 2) := le_max_left _ _
        rw [hmin]
        nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖x‖]
      · have hx1' : 1 < ‖x‖ := not_le.mp hx1
        have hmin : min (‖x‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith [norm_nonneg x])
        have hx2 : ‖x‖ ^ 2 ≤ h ^ 2 := by nlinarith [norm_nonneg x]
        have hmax : h ^ 2 ≤ max 1 (h ^ 2) := le_max_right _ _
        rw [hmin, mul_one]
        nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖x‖]
    have hKle : 4 * ‖u‖ ^ 2 * max 1 (h ^ 2) ≤ K := le_max_left _ _
    have hnon : 0 ≤ min (‖x‖ ^ 2) 1 := le_min (sq_nonneg ‖x‖) zero_le_one
    exact hθ.trans (hbound.trans (mul_le_mul_of_nonneg_right hKle hnon))
  · have hxh' : h < ‖x‖ := not_le.mp hxh
    have hR : levyRemainder h u x = cexp ((⟪u, x⟫ : ℂ) * I) - 1 := by
      unfold levyRemainder
      rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} from
        not_le.mpr hxh')]
      ring
    rw [hR]
    have hnorm : ‖cexp ((⟪u, x⟫ : ℂ) * I) - 1‖ ≤ 2 := by
      have hexp : ‖cexp ((⟪u, x⟫ : ℂ) * I)‖ = 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      calc
        ‖cexp ((⟪u, x⟫ : ℂ) * I) - 1‖
            ≤ ‖cexp ((⟪u, x⟫ : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hexp, norm_one]; norm_num
    have hmin_pos : 0 < min (h ^ 2) 1 := lt_min (sq_pos_of_pos hh) one_pos
    have hmin_ge : min (h ^ 2) 1 ≤ min (‖x‖ ^ 2) 1 := by
      have hsq_le : h ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hh, norm_nonneg x, hxh']
      exact min_le_min hsq_le le_rfl
    have hK2 : 2 / min (h ^ 2) 1 ≤ K := le_max_right _ _
    have h2 : (2 : ℝ) ≤ (2 / min (h ^ 2) 1) * min (‖x‖ ^ 2) 1 := by
      have hcancel : (2 / min (h ^ 2) 1) * min (h ^ 2) 1 = 2 := by
        field_simp [ne_of_gt hmin_pos]
      calc
        (2 : ℝ) = (2 / min (h ^ 2) 1) * min (h ^ 2) 1 := hcancel.symm
        _ ≤ (2 / min (h ^ 2) 1) * min (‖x‖ ^ 2) 1 :=
          mul_le_mul_of_nonneg_left hmin_ge (div_nonneg zero_le_two hmin_pos.le)
    have h3 : (2 / min (h ^ 2) 1) * min (‖x‖ ^ 2) 1 ≤ K * min (‖x‖ ^ 2) 1 := by
      gcongr
    exact hnorm.trans (h2.trans h3)

/-- The Lévy remainder is integrable against any Lévy measure. -/
private lemma integrable_levyRemainder (h : ℝ) (hh : 0 < h) (u : EuclideanSpace ℝ (Fin d))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    Integrable (levyRemainder h u) ν := by
  have hbase := integrable_min_norm_sq_of_isLevyMeasure hν
  have hmeas : AEStronglyMeasurable (levyRemainder h u) ν := by
    unfold levyRemainder
    have hcexp : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ cexp (⟪u, x⟫ * I)) ν := by fun_prop
    have hind : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        {x | ‖x‖ ≤ h}.indicator (fun x ↦ (⟪u, x⟫ : ℂ) * I - (⟪u, x⟫ : ℂ) ^ 2 / 2) x) ν := by
      refine AEStronglyMeasurable.indicator ?_ (measurableSet_le (by fun_prop) measurable_const)
      fun_prop
    exact (hcexp.sub aestronglyMeasurable_const).sub hind
  set K := max (4 * ‖u‖ ^ 2 * max 1 (h ^ 2)) (2 / min (h ^ 2) 1)
  refine Integrable.mono' (hbase.const_mul K) hmeas (ae_of_all _ fun x ↦ ?_)
  exact norm_levyRemainder_le h hh u x

/-! ### Integrability on balls and annuli -/

/-- A measurable function bounded by a constant multiple of `‖x‖² ∧ 1` is integrable against a
Lévy measure. -/
private lemma integrable_of_norm_le_mul_min {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} (hν : ν.IsLevyMeasure) {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : AEStronglyMeasurable f ν) {K : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ K * min (‖x‖ ^ 2) 1) : Integrable f ν := by
  have hbase := integrable_min_norm_sq_of_isLevyMeasure hν
  refine Integrable.mono' (hbase.const_mul K) hf (ae_of_all _ fun x ↦ hbound x)

/-- A bounded measurable function supported on an annulus away from the origin is integrable against
a Lévy measure. -/
private lemma integrable_indicator_annulus_of_bounded {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {a b : ℝ} (ha : 0 < a) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : AEStronglyMeasurable f ν) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, a < ‖x‖ → ‖x‖ ≤ b → ‖f x‖ ≤ M) :
    Integrable (fun x => {x | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator f x) ν := by
  have hmin_pos : 0 < min (a ^ 2) 1 := lt_min (sq_pos_of_pos ha) one_pos
  have hnorm_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) :=
    continuous_norm.measurable
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b} :=
    (measurableSet_lt measurable_const hnorm_meas).inter
      (measurableSet_le hnorm_meas measurable_const)
  have hmeas : AEStronglyMeasurable
      (fun x => {x | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator f x) ν :=
    hf.indicator hset
  refine integrable_of_norm_le_mul_min hν hmeas (K := M / min (a ^ 2) 1) fun x => ?_
  by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | a < ‖x‖ ∧ ‖x‖ ≤ b}
  · rw [Set.indicator_of_mem hx]
    have hsq_ge : a ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [ha, hx.1, norm_nonneg x]
    have hmin_ge : min (a ^ 2) 1 ≤ min (‖x‖ ^ 2) 1 := min_le_min hsq_ge le_rfl
    have hfx : ‖f x‖ ≤ M := hbound x hx.1 hx.2
    calc
      ‖f x‖ ≤ M := hfx
      _ = (M / min (a ^ 2) 1) * min (a ^ 2) 1 := by field_simp [ne_of_gt hmin_pos]
      _ ≤ (M / min (a ^ 2) 1) * min (‖x‖ ^ 2) 1 :=
        mul_le_mul_of_nonneg_left hmin_ge (div_nonneg hM hmin_pos.le)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

/-- For `‖x‖ ≤ h`, `‖x‖²` is bounded by `max 1 h²` times `‖x‖² ∧ 1`. -/
private lemma norm_sq_le_max_mul_min {h : ℝ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ h) :
    ‖x‖ ^ 2 ≤ max 1 (h ^ 2) * min (‖x‖ ^ 2) 1 := by
  by_cases hx1 : ‖x‖ ≤ 1
  · rw [min_eq_left (pow_le_one₀ (norm_nonneg x) hx1)]
    have hmax : (1 : ℝ) ≤ max 1 (h ^ 2) := le_max_left _ _
    nlinarith [sq_nonneg ‖x‖]
  · have hx1' : 1 < ‖x‖ := not_le.mp hx1
    rw [min_eq_right (by nlinarith [norm_nonneg x])]
    rw [mul_one]
    exact le_max_of_le_right (by nlinarith [norm_nonneg x])

/-- The coordinate product is integrable on the closed ball of radius `h > 0`. -/
private lemma integrable_indicator_ball_coord_mul {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {h : ℝ} (i j : Fin d) :
    Integrable (fun x => {x | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x) ν := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) => {x | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x) ν :=
    (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x i * x j)).aestronglyMeasurable.indicator
      (measurableSet_le (by fun_prop) measurable_const)
  refine integrable_of_norm_le_mul_min hν hmeas (K := max 1 (h ^ 2)) fun x => ?_
  by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
  · rw [Set.indicator_of_mem hx]
    have hxi : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    have hxj : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
    have hnorm : ‖x i * x j‖ ≤ ‖x‖ ^ 2 := by
      rw [norm_mul]
      calc ‖x i‖ * ‖x j‖ ≤ ‖x‖ * ‖x‖ := mul_le_mul hxi hxj (norm_nonneg _) (norm_nonneg _)
        _ = ‖x‖ ^ 2 := by ring
    exact hnorm.trans (norm_sq_le_max_mul_min x hx)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

/-- The squared inner product is integrable on the closed ball of radius `h > 0`. -/
private lemma integrable_indicator_ball_inner_sq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {h : ℝ} (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x => {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x) ν := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) => {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x) ν :=
    (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (⟪u, x⟫ : ℝ) ^ 2)).aestronglyMeasurable.indicator
      (measurableSet_le (by fun_prop) measurable_const)
  refine integrable_of_norm_le_mul_min hν hmeas
    (K := ‖u‖ ^ 2 * max 1 (h ^ 2)) fun x => ?_
  by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
  · rw [Set.indicator_of_mem hx]
    have hinner : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    have hsq : (⟪u, x⟫ : ℝ) ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg ⟪u, x⟫) hinner 2
      simpa [sq_abs, mul_pow] using this
    have hnorm : ‖(⟪u, x⟫ : ℝ) ^ 2‖ = (⟪u, x⟫ : ℝ) ^ 2 := by
      have hnn : 0 ≤ (⟪u, x⟫ : ℝ) ^ 2 := sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm]
    calc
      (⟪u, x⟫ : ℝ) ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := hsq
      _ ≤ ‖u‖ ^ 2 * (max 1 (h ^ 2) * min (‖x‖ ^ 2) 1) :=
        mul_le_mul_of_nonneg_left (norm_sq_le_max_mul_min x hx) (sq_nonneg _)
      _ = ‖u‖ ^ 2 * max 1 (h ^ 2) * min (‖x‖ ^ 2) 1 := by ring
  · rw [Set.indicator_of_notMem hx, norm_zero]
    positivity

/-! ### Integrals of linear and quadratic pieces -/

/-- The integral of the inner product against a set equals the inner product with the vector
integral, when the vector integral exists. -/
private lemma integral_indicator_inner_real_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (s.indicator id) ν) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, s.indicator (fun x => ⟪u, x⟫) x ∂ν = ⟪u, ∫ x, s.indicator id x ∂ν⟫ := by
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) => s.indicator (fun y => ⟪u, y⟫) x) =
      fun x => (innerSL ℝ u) (s.indicator id x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  rw [hcomp]
  exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ u) hint

/-- The complex version of `integral_indicator_inner_real_eq`, with the factor `i`. -/
private lemma integral_indicator_inner_complex_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {s : Set (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (s.indicator id) ν) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, s.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x ∂ν =
      ((⟪u, ∫ x, s.indicator id x ∂ν⟫ : ℝ) : ℂ) * I := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) =>
        s.indicator (fun y => (⟪u, y⟫ : ℂ) * I) x) =
      fun x => I * (s.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ)) x) := by
    funext x
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx, mul_comm]
  rw [h1, integral_const_mul]
  have h2 : (fun x : EuclideanSpace ℝ (Fin d) =>
        s.indicator (fun y => ((⟪u, y⟫ : ℝ) : ℂ)) x) =
      fun x => ((s.indicator (fun y => ⟪u, y⟫) x : ℝ) : ℂ) := by
    funext x
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  rw [h2, integral_complex_ofReal, integral_indicator_inner_real_eq hint u]
  ring

/-- Indicator of the ball of radius `h` minus the indicator of the unit ball, decomposed into two
annuli. -/
private lemma indicator_ball_sub_ball {F : Type*} [AddCommGroup F] [Zero F] (h : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    (fun x => ({x | ‖x‖ ≤ h}.indicator f x) - ({x | ‖x‖ ≤ 1}.indicator f x)) =
      fun x => ({x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator f x) -
        ({x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator f x) := by
  funext x
  by_cases hxh : ‖x‖ ≤ h <;> by_cases hx1 : ‖x‖ ≤ 1
  · have hnot1 : x ∉ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h} := by
      rintro ⟨hlt, _⟩; exact (not_lt.mpr hx1) hlt
    have hnot2 : x ∉ {x | h < ‖x‖ ∧ ‖x‖ ≤ 1} := by
      rintro ⟨hlt, _⟩; exact (not_lt.mpr hxh) hlt
    simp [Set.indicator, hxh, hx1, hnot1, hnot2]
  · have hmem1 : x ∈ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h} := ⟨not_le.mp hx1, hxh⟩
    have hnot2 : x ∉ {x | h < ‖x‖ ∧ ‖x‖ ≤ 1} := by
      rintro ⟨hlt, _⟩; exact (not_lt.mpr hxh) hlt
    simp [Set.indicator, hxh, hx1, hmem1, hnot2]
  · have hnot1 : x ∉ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h} := by
      rintro ⟨_, hle⟩; exact hxh hle
    have hmem2 : x ∈ {x | h < ‖x‖ ∧ ‖x‖ ≤ 1} := ⟨not_le.mp hxh, hx1⟩
    simp [Set.indicator, hxh, hx1, hnot1, hmem2]
  · have hnot1 : x ∉ {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h} := by
      rintro ⟨_, hle⟩; exact hxh hle
    have hnot2 : x ∉ {x | h < ‖x‖ ∧ ‖x‖ ≤ 1} := by
      rintro ⟨_, hle⟩; exact hx1 hle
    simp [Set.indicator, hxh, hx1, hnot1, hnot2]

/-- The quadratic form of `truncCov` splits into the covariance quadratic form and the integral of
`⟨u, x⟩²` over the ball. -/
private lemma truncCov_quad_eq (T : LevyTriple d) {h : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) :
    (∑ i, ∑ j, u i * T.truncCov h i j * u j : ℝ) =
      (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) +
        ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂T.levy := by
  set ν := T.levy
  set A := {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
  have hAmeas : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hint_coord : ∀ i j : Fin d, Integrable (fun x => A.indicator (fun x => x i * x j) x) ν := by
    intro i j
    exact integrable_indicator_ball_coord_mul T.isLevyMeasure i j
  have hint_term : ∀ i j : Fin d,
      Integrable (fun x => A.indicator (fun x => u i * x i * x j * u j) x) ν := by
    intro i j
    have h := (hint_coord i j).const_mul (u i * u j)
    refine h.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx, mul_assoc, mul_left_comm, mul_comm]
  have hterm : ∀ i j : Fin d,
      u i * T.truncCov h i j * u j =
        u i * T.cov i j * u j +
          ∫ x, A.indicator (fun x => u i * x i * x j * u j) x ∂ν := by
    intro i j
    have hint_eq : (∫ x, A.indicator (fun x => u i * x i * x j * u j) x ∂ν) =
        u i * (∫ x in A, x i * x j ∂ν) * u j := by
      have hfun : (fun x => A.indicator (fun x => u i * x i * x j * u j) x) =
          fun x => u i * (A.indicator (fun x => x i * x j) x * u j) := by
        funext x
        by_cases hx : x ∈ A <;> simp [Set.indicator, hx, mul_assoc, mul_left_comm, mul_comm]
      rw [hfun, integral_const_mul, integral_mul_const, ← integral_indicator hAmeas]
      ring
    rw [LevyTriple.truncCov, hint_eq]
    ring
  have hsum_int_i : ∫ x, (∑ i : Fin d, ∑ j : Fin d,
        A.indicator (fun x => u i * x i * x j * u j) x) ∂ν =
      ∑ i : Fin d, ∫ x, (∑ j : Fin d,
        A.indicator (fun x => u i * x i * x j * u j) x) ∂ν := by
    have hInt_i : ∀ i : Fin d, Integrable (fun x => ∑ j : Fin d,
        A.indicator (fun x => u i * x i * x j * u j) x) ν := by
      intro i
      simpa using (integrable_finsetSum Finset.univ (fun j _ => hint_term i j))
    simpa using (integral_finsetSum Finset.univ (fun i _ => hInt_i i))
  have hsum_int_j : ∀ i : Fin d, ∫ x, (∑ j : Fin d,
        A.indicator (fun x => u i * x i * x j * u j) x) ∂ν =
      ∑ j : Fin d, ∫ x, A.indicator (fun x => u i * x i * x j * u j) x ∂ν := by
    intro i
    simpa using (integral_finsetSum Finset.univ (fun j _ => hint_term i j))
  have hpoint : (fun x => ∑ i : Fin d, ∑ j : Fin d,
        A.indicator (fun x => u i * x i * x j * u j) x) =
      A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      rw [← inner_sq_eq_double_sum]
    · simp [Set.indicator_of_notMem hx]
  calc
    (∑ i, ∑ j, u i * T.truncCov h i j * u j : ℝ)
        = ∑ i : Fin d, ∑ j : Fin d,
            (u i * T.cov i j * u j +
              ∫ x, A.indicator (fun x => u i * x i * x j * u j) x ∂ν) := by
          simp_rw [hterm]
    _ = (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) +
          ∑ i : Fin d, ∑ j : Fin d,
            ∫ x, A.indicator (fun x => u i * x i * x j * u j) x ∂ν := by
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) +
          ∫ x, ∑ i : Fin d, ∑ j : Fin d,
            A.indicator (fun x => u i * x i * x j * u j) x ∂ν := by
          rw [hsum_int_i]
          congr 1
          exact Finset.sum_congr rfl fun i _ => (hsum_int_j i).symm
    _ = (∑ i, ∑ j, u i * T.cov i j * u j : ℝ) +
          ∫ x, A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν := by
          rw [hpoint]

/-- The inner product with the truncated drift in terms of the two annulus integrals. -/
private lemma truncDrift_inner_eq (T : LevyTriple d) {h : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, T.truncDrift h⟫ = ⟪u, T.drift⟫ -
      ⟪u, ∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂T.levy⟫ +
      ⟪u, ∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂T.levy⟫ := by
  unfold LevyTriple.truncDrift
  rw [inner_add_right, inner_sub_right]

/-- The complex integral of `θ²/2` over the ball is half the real integral of `θ²`. -/
private lemma integral_indicator_ball_inner_sq_div_two_complex
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {h : ℝ} (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x ∂ν =
      (((∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν) / 2 : ℝ) : ℂ) := by
  have hfun : (fun x => {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x) =
      fun x => (({x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x / 2 : ℝ) : ℂ) := by
    funext x
    by_cases hx : x ∈ {x | ‖x‖ ≤ h}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      push_cast
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  rw [hfun, integral_complex_ofReal]
  congr 1
  have hfun2 : (fun x => {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x / 2) =
      fun x => (1 / 2 : ℝ) * {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x := by
    funext x; ring
  rw [hfun2, integral_const_mul]
  ring

/-- The annulus `a < ‖x‖ ≤ b` is measurable. -/
private lemma measurableSet_annulus_strict_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (a b : ℝ) :
    MeasurableSet {x : E | a < ‖x‖ ∧ ‖x‖ ≤ b} :=
  (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)

/-- The identity is integrable on an annulus `a < ‖x‖ ≤ b` with `0 < a` and `0 ≤ b` against a Lévy
measure. -/
private lemma integrable_annulus_id {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Integrable (fun x => {x | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator id x) ν := by
  refine integrable_indicator_annulus_of_bounded hν ha (by fun_prop) hb ?_
  intro x _ hxle
  exact hxle

/-- The complex inner product is integrable on an annulus `a < ‖x‖ ≤ b` with `0 < a` and `0 ≤ b`
against a Lévy measure. -/
private lemma integrable_annulus_inner_complex {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x => {x | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator
      (fun x => (⟪u, x⟫ : ℂ) * I) x) ν := by
  refine integrable_indicator_annulus_of_bounded hν ha (by fun_prop)
    (mul_nonneg (norm_nonneg u) hb) ?_
  intro x _ hxle
  have hinner : |⟪u, x⟫| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
  have hnorm : ‖(⟪u, x⟫ : ℂ) * I‖ = |⟪u, x⟫| := by
    simp [Complex.norm_I]
  rw [hnorm]
  exact hinner.trans (mul_le_mul_of_nonneg_left hxle (norm_nonneg u))

/-- The squared inner product divided by two, made complex, is integrable on a closed ball against a
Lévy measure. -/
private lemma integrable_indicator_ball_inner_sq_div_two_complex
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) {h : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x => {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x) ν := by
  have hreal0 := (integrable_indicator_ball_inner_sq hν (h := h) u).div_const 2
  have hreal : Integrable (fun x => {x | ‖x‖ ≤ h}.indicator
      (fun x => (⟪u, x⟫ : ℝ) ^ 2 / 2) x) ν := by
    refine hreal0.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} <;>
      simp [Set.indicator, hx]
  refine hreal.ofReal.congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

/-- The pointwise difference of the remainders at radii `h` and `1`, split into linear and quadratic
parts on the relevant annuli and balls. -/
private lemma levyRemainder_sub_one (h : ℝ) (u x : EuclideanSpace ℝ (Fin d)) :
    levyRemainder h u x - levyRemainder 1 u x =
      ({x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x -
        {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) +
      ({x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x -
        {x | ‖x‖ ≤ 1}.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x) := by
  set F : EuclideanSpace ℝ (Fin d) → ℂ := fun y =>
    (⟪u, y⟫ : ℂ) * I - (⟪u, y⟫ : ℂ) ^ 2 / 2
  have hF := congrFun (indicator_ball_sub_ball (d := d) h F) x
  have hQ := congrFun (indicator_ball_sub_ball (d := d) h
    (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2)) x
  have hind_sub : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      S.indicator F x = S.indicator (fun y => (⟪u, y⟫ : ℂ) * I) x -
        S.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x := by
    intro S
    by_cases hx : x ∈ S <;> simp [F, Set.indicator, hx]
  unfold levyRemainder
  have hleft : cexp (⟪u, x⟫ * I) - 1 - {x | ‖x‖ ≤ h}.indicator F x -
      (cexp (⟪u, x⟫ * I) - 1 - {x | ‖x‖ ≤ 1}.indicator F x) =
      ({x | ‖x‖ ≤ 1}.indicator F x - {x | ‖x‖ ≤ h}.indicator F x) := by ring
  rw [hleft]
  have hF' : {x | ‖x‖ ≤ 1}.indicator F x - {x | ‖x‖ ≤ h}.indicator F x =
      {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator F x -
        {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator F x := by
    have hneg : {x | ‖x‖ ≤ 1}.indicator F x - {x | ‖x‖ ≤ h}.indicator F x =
        -({x | ‖x‖ ≤ h}.indicator F x - {x | ‖x‖ ≤ 1}.indicator F x) := by ring
    rw [hneg, hF]
    ring
  rw [hF']
  rw [hind_sub {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}, hind_sub {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}]
  have hQ' : {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x -
      {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x =
      {x | ‖x‖ ≤ h}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x -
        {x | ‖x‖ ≤ 1}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x := by
    exact hQ.symm
  have hring : ({x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun y => (⟪u, y⟫ : ℂ) * I) x -
      {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x) -
      ({x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun y => (⟪u, y⟫ : ℂ) * I) x -
        {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x) =
      ({x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun y => (⟪u, y⟫ : ℂ) * I) x -
        {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun y => (⟪u, y⟫ : ℂ) * I) x) +
      ({x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x -
        {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}.indicator (fun y => (⟪u, y⟫ : ℂ) ^ 2 / 2) x) := by ring
  rw [hring, hQ']

/-- [kallenberg2021], Theorem 7.7: the Lévy–Khinchin exponent written with the truncated
characteristics at a radius `h` and the Taylor remainder `levyRemainder`. -/
theorem levyExponent_eq_levyRemainder (T : LevyTriple d) {h : ℝ} (hh : 0 < h)
    (u : EuclideanSpace ℝ (Fin d)) :
    levyExponent T u = ⟪u, T.truncDrift h⟫ * I -
      (∑ i, ∑ j, u i * T.truncCov h i j * u j : ℝ) / 2 + ∫ x, levyRemainder h u x ∂T.levy := by
  set ν := T.levy
  set A_h : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h}
  set A_1 : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ 1}
  set B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}
  set C : Set (EuclideanSpace ℝ (Fin d)) := {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}
  set q : ℝ := ∑ i, ∑ j, u i * T.cov i j * u j
  set Qh : ℝ := ∫ x, A_h.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν
  set Q1 : ℝ := ∫ x, A_1.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν
  set J_C : EuclideanSpace ℝ (Fin d) := ∫ x in C, x ∂ν
  set J_B : EuclideanSpace ℝ (Fin d) := ∫ x in B, x ∂ν
  have hB_meas : MeasurableSet B := by
    simpa [B] using (measurableSet_annulus_strict_le (E := EuclideanSpace ℝ (Fin d)) (a := 1) (b := h))
  have hC_meas : MeasurableSet C := by
    simpa [C] using (measurableSet_annulus_strict_le (E := EuclideanSpace ℝ (Fin d)) (a := h) (b := 1))
  have hB_id : Integrable (B.indicator id) ν := by
    simpa [B, ν] using integrable_annulus_id (d := d) (ν := ν) T.isLevyMeasure
      (a := 1) (b := h) one_pos hh.le
  have hC_id : Integrable (C.indicator id) ν := by
    simpa [C, ν] using integrable_annulus_id (d := d) (ν := ν) T.isLevyMeasure
      (a := h) (b := 1) hh zero_le_one
  have hB_lin : Integrable (B.indicator (fun x => (⟪u, x⟫ : ℂ) * I)) ν := by
    simpa [B, ν] using integrable_annulus_inner_complex (d := d) (ν := ν) T.isLevyMeasure
      (a := 1) (b := h) one_pos hh.le u
  have hC_lin : Integrable (C.indicator (fun x => (⟪u, x⟫ : ℂ) * I)) ν := by
    simpa [C, ν] using integrable_annulus_inner_complex (d := d) (ν := ν) T.isLevyMeasure
      (a := h) (b := 1) hh zero_le_one u
  have hAh_q : Integrable (A_h.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2)) ν := by
    simpa [A_h, ν] using integrable_indicator_ball_inner_sq_div_two_complex
      (d := d) (ν := ν) T.isLevyMeasure (h := h) u
  have hA1_q : Integrable (A_1.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2)) ν := by
    simpa [A_1, ν] using integrable_indicator_ball_inner_sq_div_two_complex
      (d := d) (ν := ν) T.isLevyMeasure (h := 1) u
  have hR_h : Integrable (levyRemainder h u) ν := by
    simpa [ν] using integrable_levyRemainder h hh u T.isLevyMeasure
  have hR_1 : Integrable (levyRemainder 1 u) ν := by
    simpa [ν] using integrable_levyRemainder 1 one_pos u T.isLevyMeasure
  have hAh_q_val : ∫ x, A_h.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x ∂ν =
      ((Qh / 2 : ℝ) : ℂ) := by
    simpa [A_h, Qh, ν] using
      integral_indicator_ball_inner_sq_div_two_complex (d := d) (ν := ν) (h := h) u
  have hA1_q_val : ∫ x, A_1.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x ∂ν =
      ((Q1 / 2 : ℝ) : ℂ) := by
    simpa [A_1, Q1, ν] using
      integral_indicator_ball_inner_sq_div_two_complex (d := d) (ν := ν) (h := 1) u
  have hC_lin_val : ∫ x, C.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x ∂ν =
      ((⟪u, J_C⟫ : ℝ) : ℂ) * I := by
    rw [integral_indicator_inner_complex_eq (ν := ν) (s := C) hC_id u]
    congr 2
    simp [J_C, integral_indicator hC_meas]
  have hB_lin_val : ∫ x, B.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x ∂ν =
      ((⟪u, J_B⟫ : ℝ) : ℂ) * I := by
    rw [integral_indicator_inner_complex_eq (ν := ν) (s := B) hB_id u]
    congr 2
    simp [J_B, integral_indicator hB_meas]
  have hquad : (∑ i, ∑ j, u i * T.truncCov h i j * u j : ℝ) = q + Qh := by
    simpa [q, Qh, A_h, ν] using truncCov_quad_eq (h := h) T u
  have hdrift : ⟪u, T.truncDrift h⟫ = ⟪u, T.drift⟫ - ⟪u, J_C⟫ + ⟪u, J_B⟫ := by
    simpa [J_C, J_B, B, C, ν] using truncDrift_inner_eq (h := h) T u
  have hdiff_fun : (fun x => levyRemainder h u x - levyRemainder 1 u x) =
      fun x => (C.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x -
        B.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) +
        (A_h.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x -
          A_1.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x) := by
    funext x
    simpa [C, B, A_h, A_1] using levyRemainder_sub_one h u x
  have hdiff_val : ∫ x, levyRemainder h u x ∂ν - ∫ x, levyRemainder 1 u x ∂ν =
      ((⟪u, J_C⟫ : ℝ) : ℂ) * I - ((⟪u, J_B⟫ : ℝ) : ℂ) * I +
        (((Qh / 2 : ℝ) : ℂ) - ((Q1 / 2 : ℝ) : ℂ)) := by
    rw [← integral_sub hR_h hR_1, hdiff_fun]
    have hC_B : Integrable (fun x => C.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x -
        B.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) ν := hC_lin.sub hB_lin
    have hAh_A1 : Integrable (fun x => A_h.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x -
        A_1.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x) ν := hAh_q.sub hA1_q
    rw [integral_add hC_B hAh_A1, integral_sub hC_lin hB_lin, integral_sub hAh_q hA1_q,
      hC_lin_val, hB_lin_val, hAh_q_val, hA1_q_val]
  have hExp_val : (∫ x, (cexp (⟪u, x⟫ * I) - 1 -
      {x | ‖x‖ ≤ 1}.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) ∂ν) =
      (∫ x, levyRemainder 1 u x ∂ν) - ((Q1 / 2 : ℝ) : ℂ) := by
    have hfun : (fun x => cexp (⟪u, x⟫ * I) - 1 -
        {x | ‖x‖ ≤ 1}.indicator (fun x => (⟪u, x⟫ : ℂ) * I) x) =
        fun x => levyRemainder 1 u x -
          {x | ‖x‖ ≤ 1}.indicator (fun x => (⟪u, x⟫ : ℂ) ^ 2 / 2) x := by
      funext x
      unfold levyRemainder
      by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
        ring
    rw [hfun, integral_sub hR_1 hA1_q, hA1_q_val]
  have hLHS : levyExponent T u =
      ((⟪u, T.drift⟫ : ℂ) * I - (q : ℂ) / 2 + ∫ x, levyRemainder 1 u x ∂ν) -
        ((Q1 / 2 : ℝ) : ℂ) := by
    unfold levyExponent
    rw [hExp_val]
    simp only [q, ν]
    push_cast
    ring
  have hrhs : (⟪u, T.truncDrift h⟫ : ℂ) * I -
        (∑ i, ∑ j, u i * T.truncCov h i j * u j : ℝ) / 2 +
        ∫ x, levyRemainder h u x ∂ν =
      ((⟪u, T.drift⟫ : ℂ) * I - (q : ℂ) / 2 + ∫ x, levyRemainder 1 u x ∂ν) -
        ((Q1 / 2 : ℝ) : ℂ) := by
    rw [hquad]
    have h1 : (⟪u, T.truncDrift h⟫ : ℂ) =
        (⟪u, T.drift⟫ : ℂ) - (⟪u, J_C⟫ : ℂ) + (⟪u, J_B⟫ : ℂ) := by
      rw [hdrift]
      push_cast
      ring
    have h2 : ((q + Qh : ℝ) : ℂ) / 2 = (q : ℂ) / 2 + ((Qh / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hRsplit : (∫ x, levyRemainder h u x ∂ν) =
        (∫ x, levyRemainder 1 u x ∂ν) +
          ((∫ x, levyRemainder h u x ∂ν) - (∫ x, levyRemainder 1 u x ∂ν)) := by ring
    rw [h1, h2, hRsplit, hdiff_val]
    push_cast
    ring
  calc
    levyExponent T u =
        ((⟪u, T.drift⟫ : ℂ) * I - (q : ℂ) / 2 + ∫ x, levyRemainder 1 u x ∂ν) -
          ((Q1 / 2 : ℝ) : ℂ) := hLHS
    _ = ⟪u, T.truncDrift h⟫ * I -
          (∑ i, ∑ j, u i * T.truncCov h i j * u j : ℝ) / 2 +
          ∫ x, levyRemainder h u x ∂T.levy := by
        simpa [ν] using hrhs.symm

/-! ### Convergence of integrals against continuous compactly supported functions -/

/-- A continuous compactly supported function vanishing near the origin is integrable against a
Lévy measure. -/
private lemma integrable_of_continuous_hasCompactSupport_vanishing
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hf_zero : ∀ᶠ x in 𝓝 0, f x = 0) :
    Integrable f ν := by
  have hK : IsCompact (tsupport f) := hf_supp
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hR' : ∀ x, x ∈ tsupport f → ‖x‖ ≤ R := by
    intro x hx
    have hx' := hR hx
    simpa [Metric.mem_closedBall] using hx'
  have hbdd : BddAbove (Set.range fun x => ‖f x‖) :=
    hf_cont.norm.bddAbove_range_of_hasCompactSupport hf_supp.norm
  obtain ⟨M0, hM0⟩ := hbdd
  have hbdd_all : ∀ x, ‖f x‖ ≤ max M0 0 := fun x =>
    (hM0 ⟨x, rfl⟩).trans (le_max_left _ _)
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hf_zero
  have hr_norm : ∀ y, ‖y‖ < r → f y = 0 := by
    intro y hy
    exact hr (by simpa using hy)
  set a : ℝ := r / 2
  set b : ℝ := max R 0
  have ha : 0 < a := by positivity
  have hpoint : ∀ x, f x = {x | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator f x := by
    intro x
    by_cases hx : a < ‖x‖ ∧ ‖x‖ ≤ b
    · simp [hx]
    · simp [hx]
      by_contra hfx
      have hx_tsupp : x ∈ tsupport f := subset_tsupport f hfx
      have hx_le_b : ‖x‖ ≤ b := (hR' x hx_tsupp).trans (le_max_left _ _)
      have hx_ge_a : a ≤ ‖x‖ := by
        by_contra hlt
        have hxlt : ‖x‖ < r := by
          have hle : ‖x‖ ≤ r / 2 := by simpa [a] using le_of_not_ge hlt
          linarith [hrpos]
        exact hfx (hr_norm x hxlt)
      have hne : a ≠ ‖x‖ := by
        intro heq
        have hxlt : ‖x‖ < r := by
          have heq' : r / 2 = ‖x‖ := by simpa [a] using heq
          linarith [hrpos]
        exact hfx (hr_norm x hxlt)
      exact hx ⟨lt_of_le_of_ne hx_ge_a hne, hx_le_b⟩
  have hint : Integrable (fun x => {x | a < ‖x‖ ∧ ‖x‖ ≤ b}.indicator f x) ν :=
    integrable_indicator_annulus_of_bounded hν ha hf_cont.aestronglyMeasurable
      (le_max_right M0 0) (fun x _ _ => hbdd_all x)
  exact hint.congr (ae_of_all _ fun x => (hpoint x).symm)

/-- Convergence of integrals of real continuous compactly supported functions vanishing near the
origin under punctured vague convergence. -/
private lemma tendsto_integral_continuous_compact_vanishing_real
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured ν atTop ν₀)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_zero : ∀ᶠ x in 𝓝 0, g x = 0) :
    Tendsto (fun n ↦ ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂ν₀)) := by
  let gpos : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max (g x) 0
  let gneg : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max (-g x) 0
  have hpos_cont : Continuous gpos := hg_cont.max continuous_const
  have hneg_cont : Continuous gneg := hg_cont.neg.max continuous_const
  have hpos_sub : Function.support gpos ⊆ Function.support g := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro hgx
    exact hx (by simp [gpos, hgx])
  have hneg_sub : Function.support gneg ⊆ Function.support g := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro hgx
    exact hx (by simp [gneg, hgx])
  have hpos_supp : HasCompactSupport gpos :=
    IsCompact.of_isClosed_subset hg_supp (isClosed_tsupport gpos)
      (closure_mono hpos_sub)
  have hneg_supp : HasCompactSupport gneg :=
    IsCompact.of_isClosed_subset hg_supp (isClosed_tsupport gneg)
      (closure_mono hneg_sub)
  have hpos_zero : ∀ᶠ x in 𝓝 0, gpos x = 0 :=
    hg_zero.mono fun x hx => by simp [gpos, hx]
  have hneg_zero : ∀ᶠ x in 𝓝 0, gneg x = 0 :=
    hg_zero.mono fun x hx => by simp [gneg, hx]
  have hg_cocomp : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), g x = 0 := by
    refine Filter.eventually_of_mem
      ((hg_supp : IsCompact (tsupport g)).compl_mem_cocompact) fun x hx => ?_
    by_contra hxne
    exact hx (subset_tsupport g hxne)
  have hpos_cocomp : Tendsto gpos (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hg_cocomp] with x hx
    simp [gpos, hx]
  have hneg_cocomp : Tendsto gneg (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hg_cocomp] with x hx
    simp [gneg, hx]
  have htest_pos : IsPuncturedTest gpos :=
    ⟨hpos_cont, fun x => le_max_right _ _, hpos_zero, ⟨0, hpos_cocomp⟩⟩
  have htest_neg : IsPuncturedTest gneg :=
    ⟨hneg_cont, fun x => le_max_right _ _, hneg_zero, ⟨0, hneg_cocomp⟩⟩
  have hval_pos : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ENNReal.ofReal (∫ x, gpos x ∂μ) = ∫⁻ x, ENNReal.ofReal (gpos x) ∂μ := by
    intro μ hμ
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_of_continuous_hasCompactSupport_vanishing hμ hpos_cont hpos_supp hpos_zero)
      (ae_of_all _ fun x => le_max_right _ _)
  have hval_neg : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ENNReal.ofReal (∫ x, gneg x ∂μ) = ∫⁻ x, ENNReal.ofReal (gneg x) ∂μ := by
    intro μ hμ
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_of_continuous_hasCompactSupport_vanishing hμ hneg_cont hneg_supp hneg_zero)
      (ae_of_all _ fun x => le_max_right _ _)
  -- specialize the conversion with nonnegativity from the integrals
  have hpos_conv_enn : Tendsto (fun n => ENNReal.ofReal (∫ x, gpos x ∂ν n)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, gpos x ∂ν₀))) := by
    have h0 := hv gpos htest_pos
    have hn : ∀ n, ∫⁻ x, ENNReal.ofReal (gpos x) ∂ν n =
        ENNReal.ofReal (∫ x, gpos x ∂ν n) := fun n => (hval_pos (ν n) (hν n)).symm
    have hν0 := (hval_pos ν₀ hν₀).symm
    simpa [hn, hν0] using h0
  have hneg_conv_enn : Tendsto (fun n => ENNReal.ofReal (∫ x, gneg x ∂ν n)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, gneg x ∂ν₀))) := by
    have h0 := hv gneg htest_neg
    have hn : ∀ n, ∫⁻ x, ENNReal.ofReal (gneg x) ∂ν n =
        ENNReal.ofReal (∫ x, gneg x ∂ν n) := fun n => (hval_neg (ν n) (hν n)).symm
    have hν0 := (hval_neg ν₀ hν₀).symm
    simpa [hn, hν0] using h0
  have hpos_nonneg : 0 ≤ ∫ x, gpos x ∂ν₀ := integral_nonneg fun x => le_max_right _ _
  have hneg_nonneg : 0 ≤ ∫ x, gneg x ∂ν₀ := integral_nonneg fun x => le_max_right _ _
  have hpos_conv : Tendsto (fun n => ∫ x, gpos x ∂ν n) atTop (𝓝 (∫ x, gpos x ∂ν₀)) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hpos_conv_enn
    have hn : ∀ n, (ENNReal.ofReal (∫ x, gpos x ∂ν n)).toReal = ∫ x, gpos x ∂ν n := fun n =>
      ENNReal.toReal_ofReal (integral_nonneg fun x => le_max_right _ _)
    have h0 : (ENNReal.ofReal (∫ x, gpos x ∂ν₀)).toReal = ∫ x, gpos x ∂ν₀ :=
      ENNReal.toReal_ofReal hpos_nonneg
    simpa [Function.comp_def, hn, h0] using hcomp
  have hneg_conv : Tendsto (fun n => ∫ x, gneg x ∂ν n) atTop (𝓝 (∫ x, gneg x ∂ν₀)) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hneg_conv_enn
    have hn : ∀ n, (ENNReal.ofReal (∫ x, gneg x ∂ν n)).toReal = ∫ x, gneg x ∂ν n := fun n =>
      ENNReal.toReal_ofReal (integral_nonneg fun x => le_max_right _ _)
    have h0 : (ENNReal.ofReal (∫ x, gneg x ∂ν₀)).toReal = ∫ x, gneg x ∂ν₀ :=
      ENNReal.toReal_ofReal hneg_nonneg
    simpa [Function.comp_def, hn, h0] using hcomp
  have hsplit : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ∫ x, g x ∂μ = ∫ x, gpos x ∂μ - ∫ x, gneg x ∂μ := by
    intro μ hμ
    have hg_int := integrable_of_continuous_hasCompactSupport_vanishing hμ hg_cont hg_supp hg_zero
    have hpos_int :=
      integrable_of_continuous_hasCompactSupport_vanishing hμ hpos_cont hpos_supp hpos_zero
    have hneg_int :=
      integrable_of_continuous_hasCompactSupport_vanishing hμ hneg_cont hneg_supp hneg_zero
    have hfun : g = fun x => gpos x - gneg x := by
      funext x
      by_cases hx : 0 ≤ g x
      · simp [gpos, gneg, max_eq_left hx, max_eq_right (by linarith : -g x ≤ 0)]
      · have hx' : g x ≤ 0 := le_of_not_ge hx
        have hneg0 : 0 ≤ -g x := by linarith
        simp [gpos, gneg, max_eq_right hx', max_eq_left hneg0]
    rw [hfun, integral_sub hpos_int hneg_int]
  have hdiff := hpos_conv.sub hneg_conv
  have hn : ∀ n, ∫ x, g x ∂ν n = ∫ x, gpos x ∂ν n - ∫ x, gneg x ∂ν n :=
    fun n => hsplit (ν n) (hν n)
  have h0 := hsplit ν₀ hν₀
  simpa [hn, h0] using hdiff

/-- Convergence of integrals of complex continuous compactly supported functions vanishing near the
origin under punctured vague convergence. -/
private lemma tendsto_integral_continuous_compact_vanishing_complex
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured ν atTop ν₀)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_zero : ∀ᶠ x in 𝓝 0, g x = 0) :
    Tendsto (fun n ↦ ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂ν₀)) := by
  let gre : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (g x).re
  let gim : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (g x).im
  have hre_cont : Continuous gre := Complex.continuous_re.comp hg_cont
  have him_cont : Continuous gim := Complex.continuous_im.comp hg_cont
  have hre_sub : Function.support gre ⊆ Function.support g := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro hgx
    exact hx (by simp [gre, hgx])
  have him_sub : Function.support gim ⊆ Function.support g := by
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro hgx
    exact hx (by simp [gim, hgx])
  have hre_supp : HasCompactSupport gre :=
    IsCompact.of_isClosed_subset hg_supp (isClosed_tsupport gre) (closure_mono hre_sub)
  have him_supp : HasCompactSupport gim :=
    IsCompact.of_isClosed_subset hg_supp (isClosed_tsupport gim) (closure_mono him_sub)
  have hre_zero : ∀ᶠ x in 𝓝 0, gre x = 0 :=
    hg_zero.mono fun x hx => by simp [gre, hx]
  have him_zero : ∀ᶠ x in 𝓝 0, gim x = 0 :=
    hg_zero.mono fun x hx => by simp [gim, hx]
  have hre_conv : Tendsto (fun n => ∫ x, gre x ∂ν n) atTop (𝓝 (∫ x, gre x ∂ν₀)) :=
    tendsto_integral_continuous_compact_vanishing_real hν hν₀ hv hre_cont hre_supp hre_zero
  have him_conv : Tendsto (fun n => ∫ x, gim x ∂ν n) atTop (𝓝 (∫ x, gim x ∂ν₀)) :=
    tendsto_integral_continuous_compact_vanishing_real hν hν₀ hv him_cont him_supp him_zero
  have hsplit : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ∫ x, g x ∂μ =
        ((∫ x, gre x ∂μ : ℝ) : ℂ) + ((∫ x, gim x ∂μ : ℝ) : ℂ) * I := by
    intro μ hμ
    have hf : Integrable g μ :=
      integrable_of_continuous_hasCompactSupport_vanishing hμ hg_cont hg_supp hg_zero
    have h := integral_coe_re_add_coe_im (μ := μ) (f := g) hf
    have h' : ∫ x, ((g x).re : ℂ) ∂μ + (∫ x, ((g x).im : ℂ) ∂μ) * I = ∫ x, g x ∂μ := by
      simpa [RCLike.re_to_complex] using h
    have hre : ∫ x, ((g x).re : ℂ) ∂μ = ((∫ x, gre x ∂μ : ℝ) : ℂ) := by
      simpa [gre] using integral_complex_ofReal (μ := μ) (f := fun x => (g x).re)
    have him : ∫ x, ((g x).im : ℂ) ∂μ = ((∫ x, gim x ∂μ : ℝ) : ℂ) := by
      simpa [gim] using integral_complex_ofReal (μ := μ) (f := fun x => (g x).im)
    rw [← h', hre, him]
  have hre_cast : Tendsto (fun n => ((∫ x, gre x ∂ν n : ℝ) : ℂ)) atTop
      (𝓝 ((∫ x, gre x ∂ν₀ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (∫ x, gre x ∂ν₀)).comp hre_conv
  have him_cast : Tendsto (fun n => ((∫ x, gim x ∂ν n : ℝ) : ℂ)) atTop
      (𝓝 ((∫ x, gim x ∂ν₀ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (∫ x, gim x ∂ν₀)).comp him_conv
  have hsum := hre_cast.add (him_cast.mul_const I)
  have hn : ∀ n, ∫ x, g x ∂ν n =
      ((∫ x, gre x ∂ν n : ℝ) : ℂ) + ((∫ x, gim x ∂ν n : ℝ) : ℂ) * I :=
    fun n => hsplit (ν n) (hν n)
  have h0 := hsplit ν₀ hν₀
  simpa [hn, h0] using hsum

/-- A Lévy measure has finite mass outside any ball of positive radius. -/
private lemma measure_norm_ge_lt_top {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {a : ℝ} (ha : 0 < a) :
    ν {x | a ≤ ‖x‖} < ∞ := by
  set c : ℝ := min (a ^ 2) 1 with hc_def
  have hc : 0 < c := lt_min (sq_pos_of_pos ha) one_pos
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hbound : ∀ x : EuclideanSpace ℝ (Fin d),
      {x | a ≤ ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x ≤
        ENNReal.ofReal c⁻¹ * min (‖x‖ₑ ^ 2) 1 := by
    intro x
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | a ≤ ‖x‖}
    · rw [Set.indicator_of_mem hx]
      have hmin_ge : ENNReal.ofReal c ≤ min (‖x‖ₑ ^ 2) 1 := by
        have h1 : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
          rw [enorm_eq_ofReal_norm, ENNReal.ofReal_pow (norm_nonneg x)]
        have h2 : min (‖x‖ₑ ^ 2) 1 = ENNReal.ofReal (min (‖x‖ ^ 2) 1) := by
          rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
        rw [h2]
        apply ENNReal.ofReal_le_ofReal
        have hx' : a ≤ ‖x‖ := hx
        have hsq : a ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ ha.le hx' 2
        exact min_le_min hsq le_rfl
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal c⁻¹ * ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
            inv_mul_cancel₀ (ne_of_gt hc), ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal c⁻¹ * min (‖x‖ₑ ^ 2) 1 := mul_le_mul' le_rfl hmin_ge
    · rw [Set.indicator_of_notMem hx]
      positivity
  have hmeas_min : Measurable (fun x : EuclideanSpace ℝ (Fin d) => min (‖x‖ₑ ^ 2) 1) := by
    measurability
  calc
    ν {x | a ≤ ‖x‖}
        = ∫⁻ x, {x | a ≤ ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν :=
          (lintegral_indicator_one hset).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal c⁻¹ * min (‖x‖ₑ ^ 2) 1 ∂ν := lintegral_mono hbound
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν :=
          lintegral_const_mul _ hmeas_min
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.lintegral_lt_top

/-- For sufficiently small `η > 0`, the spherical shell of thickness `η` has arbitrarily small
real measure. -/
private lemma exists_eta_measure_small {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {r : ℝ} (hr : 0 < r) (hsphere : ν {x | ‖x‖ = r} = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, η < r / 2 ∧ ν.real {x | r - η ≤ ‖x‖ ∧ ‖x‖ ≤ r + 2 * η} < δ := by
  set c : ℝ := min (r / 4) 1 with hc_def
  have hc_le_r4 : c ≤ r / 4 := min_le_left _ _
  have hc_pos : 0 < c := lt_min (by linarith) one_pos
  have hc_lt_r : c < r := by linarith
  set η : ℕ → ℝ := fun k => c / ((k : ℝ) + 1) with hη_def
  set s : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k => {x | r - η k ≤ ‖x‖ ∧ ‖x‖ ≤ r + 2 * η k} with hs_def
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k => div_pos hc_pos (by positivity)
  have hη_le : ∀ k : ℕ, η k ≤ c := by
    intro k
    rw [hη_def, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith [hc_pos.le, hk0]
  have hη_tr : Tendsto η atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := c)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h0 : Tendsto (fun k : ℕ => c * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h
    have hfun : (fun k : ℕ => c * (1 / ((k : ℝ) + 1))) = η := by
      funext k
      simp only [hη_def]
      ring
    rw [hfun] at h0
    exact h0
  have hs_meas : ∀ k : ℕ, MeasurableSet (s k) := by
    intro k
    exact (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hs_anti : Antitone s := by
    intro i j hij x hx
    have hηij : η j ≤ η i := by
      rw [hη_def]
      exact div_le_div_of_nonneg_left hc_pos.le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hij)
    exact ⟨by linarith [hηij, hx.1], by linarith [hηij, hx.2]⟩
  have hshell_fin0 : ν (s 0) ≠ ⊤ := by
    have hsub : s 0 ⊆ {x : EuclideanSpace ℝ (Fin d) | r / 2 ≤ ‖x‖} := by
      intro x hx
      have hη0 : η 0 ≤ r / 4 := (hη_le 0).trans hc_le_r4
      have : r / 2 ≤ r - η 0 := by linarith
      exact this.trans hx.1
    have hfin : ν {x : EuclideanSpace ℝ (Fin d) | r / 2 ≤ ‖x‖} < ∞ :=
      measure_norm_ge_lt_top hν (by linarith)
    exact (lt_of_le_of_lt (measure_mono hsub) hfin).ne
  have hInter : (⋂ k, s k) = {x : EuclideanSpace ℝ (Fin d) | ‖x‖ = r} := by
    ext x
    constructor
    · intro hx
      have hxmem : ∀ k, r - η k ≤ ‖x‖ ∧ ‖x‖ ≤ r + 2 * η k :=
        fun k => Set.mem_iInter.mp hx k
      have hge : r ≤ ‖x‖ := by
        by_contra hlt
        have hpos : 0 < r - ‖x‖ := sub_pos.mpr (not_le.mp hlt)
        have hev : ∀ᶠ k in atTop, η k < r - ‖x‖ :=
          hη_tr.eventually (Iio_mem_nhds hpos)
        obtain ⟨k, hk⟩ := hev.exists
        have h1 := (hxmem k).1
        linarith
      have hle : ‖x‖ ≤ r := by
        by_contra hlt
        have hpos : 0 < ‖x‖ - r := sub_pos.mpr (not_le.mp hlt)
        have h2tr : Tendsto (fun k : ℕ => 2 * η k) atTop (𝓝 0) := by
          simpa using hη_tr.const_mul 2
        have hev : ∀ᶠ k in atTop, 2 * η k < ‖x‖ - r :=
          h2tr.eventually (Iio_mem_nhds hpos)
        obtain ⟨k, hk⟩ := hev.exists
        have h2 := (hxmem k).2
        linarith
      exact le_antisymm hle hge
    · intro hx
      rw [Set.mem_iInter]
      intro k
      have hxval : ‖x‖ = r := hx
      have hηk := hη_pos k
      constructor <;> linarith [hxval, hηk]
  have hconv_enn : Tendsto (fun k : ℕ => ν (s k)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop (μ := ν)
      (fun k => (hs_meas k).nullMeasurableSet) hs_anti ⟨0, hshell_fin0⟩
    simpa [Function.comp_def, hInter, hsphere] using h
  have hconv_real : Tendsto (fun k : ℕ => ν.real (s k)) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hconv_enn
    simpa [Function.comp_def, measureReal_def] using hcomp
  have hev : ∀ᶠ k in atTop, ν.real (s k) < δ := hconv_real.eventually (Iio_mem_nhds hδ)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨η k, hη_pos k, ?_, hk⟩
  exact (hη_le k).trans_lt (by linarith [hc_le_r4, hr])

/-- If a continuous compactly supported function vanishing near the origin is at least `1` on a
finite-measure set, then the real measure of that set is bounded by its integral. -/
private lemma measureReal_le_integral_of_continuous
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsLevyMeasure)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_zero : ∀ᶠ x in 𝓝 0, φ x = 0)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hge : ∀ x ∈ s, 1 ≤ φ x) :
    μ.real s ≤ ∫ x, φ x ∂μ := by
  have hφ_int :=
    integrable_of_continuous_hasCompactSupport_vanishing hμ hφ_cont hφ_supp hφ_zero
  have hof := ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nonneg)
  have hlin : μ s ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂μ := by
    rw [← lintegral_indicator_one hs]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      simpa using ENNReal.ofReal_le_ofReal (hge x hx)
    · rw [Set.indicator_of_notMem hx]
      positivity
  calc
    μ.real s = (μ s).toReal := rfl
    _ ≤ (∫⁻ x, ENNReal.ofReal (φ x) ∂μ).toReal := by
      exact ENNReal.toReal_mono (by rw [← hof]; exact ENNReal.ofReal_ne_top) hlin
    _ = (ENNReal.ofReal (∫ x, φ x ∂μ)).toReal := by rw [hof]
    _ = ∫ x, φ x ∂μ := ENNReal.toReal_ofReal (integral_nonneg hφ_nonneg)

/-- If a continuous compactly supported function vanishing near the origin is bounded by `1` and
supported in a finite-measure set, then its integral is bounded by the real measure of that set. -/
private lemma integral_le_measureReal_of_continuous
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsLevyMeasure)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hφ_zero : ∀ᶠ x in 𝓝 0, φ x = 0)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) (hfinite : μ s ≠ ⊤)
    (hle : ∀ x, φ x ≤ s.indicator (fun _ => (1 : ℝ)) x) :
    ∫ x, φ x ∂μ ≤ μ.real s := by
  have hφ_int :=
    integrable_of_continuous_hasCompactSupport_vanishing hμ hφ_cont hφ_supp hφ_zero
  have hof := ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nonneg)
  have hlin : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ μ s := by
    rw [← lintegral_indicator_one hs]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      have hle' := hle x
      rw [Set.indicator_of_mem hx] at hle'
      exact ENNReal.ofReal_le_one.mpr hle'
    · rw [Set.indicator_of_notMem hx]
      have hle' := hle x
      rw [Set.indicator_of_notMem hx] at hle'
      have hzero : φ x = 0 := le_antisymm hle' (hφ_nonneg x)
      rw [hzero]
      simp
  calc
    ∫ x, φ x ∂μ = (ENNReal.ofReal (∫ x, φ x ∂μ)).toReal :=
      (ENNReal.toReal_ofReal (integral_nonneg hφ_nonneg)).symm
    _ = (∫⁻ x, ENNReal.ofReal (φ x) ∂μ).toReal := by rw [hof]
    _ ≤ (μ s).toReal := ENNReal.toReal_mono hfinite hlin
    _ = μ.real s := rfl

/-- A nonnegative integrable function bounded by `M` on a finite-measure set and vanishing outside
it has integral at most `M` times the real measure of the set. -/
private lemma integral_le_const_mul_measureReal_of_bound
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f μ) (hf_nonneg : ∀ x, 0 ≤ f x)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hfinite : μ s ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, f x ≤ M * s.indicator (fun _ => (1 : ℝ)) x) :
    ∫ x, f x ∂μ ≤ M * μ.real s := by
  have hof := ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg)
  have hfun : (∫⁻ x, ENNReal.ofReal M * s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) =
      ENNReal.ofReal M * μ s := by
    rw [lintegral_const_mul _ (measurable_const.indicator hs)]
    congr 1
    simpa using (MeasureTheory.lintegral_indicator_const (μ := μ) hs (1 : ℝ≥0∞))
  have hlin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal M * μ s := by
    rw [← hfun]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ s
    · have hb := hbound x
      rw [Set.indicator_of_mem hx] at hb
      have hb' : ENNReal.ofReal (f x) ≤ ENNReal.ofReal M := by
        simpa using ENNReal.ofReal_le_ofReal hb
      simpa [hx] using hb'
    · have hb := hbound x
      rw [Set.indicator_of_notMem hx] at hb
      have hzero : f x = 0 := le_antisymm (by simpa using hb) (hf_nonneg x)
      simp [hx, hzero]
  have hMfin : ENNReal.ofReal M * μ s ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfinite)).ne
  calc
    ∫ x, f x ∂μ = (ENNReal.ofReal (∫ x, f x ∂μ)).toReal :=
      (ENNReal.toReal_ofReal (integral_nonneg hf_nonneg)).symm
    _ = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by rw [hof]
    _ ≤ (ENNReal.ofReal M * μ s).toReal := ENNReal.toReal_mono hMfin hlin
    _ = M * μ.real s := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, measureReal_def]

/-- Convergence of integrals of the indicator of a closed ball times a continuous compactly
supported function, assuming the limiting measure does not charge the sphere. -/
private lemma tendsto_integral_indicator_ball_mul_complex
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured ν atTop ν₀) {r : ℝ} (hr : 0 < r)
    (hsphere : ν₀ {x | ‖x‖ = r} = 0)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) (hg_zero : ∀ᶠ x in 𝓝 0, g x = 0) :
    Tendsto (fun n ↦ ∫ x, {x | ‖x‖ ≤ r}.indicator (fun x => g x) x ∂ν n) atTop
      (𝓝 (∫ x, {x | ‖x‖ ≤ r}.indicator (fun x => g x) x ∂ν₀)) := by
  set Ar : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ r} with hAr_def
  have hAr_meas : MeasurableSet Ar :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hbdd : BddAbove (Set.range fun x => ‖g x‖) :=
    hg_cont.norm.bddAbove_range_of_hasCompactSupport hg_supp.norm
  obtain ⟨M0, hM0⟩ := hbdd
  set M : ℝ := max M0 0 with hM_def
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ x, ‖g x‖ ≤ M := fun x => (hM0 ⟨x, rfl⟩).trans (le_max_left _ _)
  have hg_int : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure → Integrable g μ :=
    fun μ hμ => integrable_of_continuous_hasCompactSupport_vanishing hμ hg_cont hg_supp hg_zero
  have hA_int : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      Integrable (fun x => Ar.indicator (fun x => g x) x) μ := by
    intro μ hμ
    have hgm : Measurable g := hg_cont.measurable
    have hmeas : AEStronglyMeasurable (fun x => Ar.indicator (fun x => g x) x) μ :=
      (hgm.indicator hAr_meas).aestronglyMeasurable
    refine Integrable.mono' (hg_int μ hμ).norm hmeas (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ar <;> simp [Set.indicator, hx]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (8 * (M + 1)) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hMδ_le : M * δ ≤ ε / 8 := by
    have hM1 : 0 < M + 1 := by linarith
    have hle : M / (M + 1) ≤ 1 := (div_le_one hM1).mpr (by linarith)
    have hrewrite : M * δ = (M / (M + 1)) * (ε / 8) := by
      rw [hδ_def]
      field_simp [ne_of_gt hM1]
    rw [hrewrite]
    calc
      (M / (M + 1)) * (ε / 8) ≤ 1 * (ε / 8) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε / 8 := one_mul _
  obtain ⟨η, hη_pos, hη_lt_r2, hshell_small⟩ :=
    exists_eta_measure_small hν₀ hr hsphere hδ_pos
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | r - η ≤ ‖x‖ ∧ ‖x‖ ≤ r + 2 * η} with hS_def
  set T : Set (EuclideanSpace ℝ (Fin d)) := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ r + η} with hT_def
  have hS_small : ν₀.real S < δ := by simpa [S] using hshell_small
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hT_meas : MeasurableSet T :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hST_fin : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure → μ S ≠ ⊤ := by
    intro μ hμ
    have hsub : S ⊆ {x : EuclideanSpace ℝ (Fin d) | r / 2 ≤ ‖x‖} := by
      intro x hx
      have h1 : r / 2 ≤ r - η := by linarith [hη_lt_r2]
      exact h1.trans hx.1
    exact (lt_of_le_of_lt (measure_mono hsub) (measure_norm_ge_lt_top hμ (by linarith))).ne
  have hTT_fin : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure → μ T ≠ ⊤ := by
    intro μ hμ
    have hsub : T ⊆ {x : EuclideanSpace ℝ (Fin d) | r / 2 ≤ ‖x‖} := by
      intro x hx
      have h1 : r / 2 ≤ r := by linarith
      exact h1.trans hx.1
    exact (lt_of_le_of_lt (measure_mono hsub) (measure_norm_ge_lt_top hμ (by linarith))).ne
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max 0 (min 1 ((r + η - ‖x‖) / η))
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    max 0 (min 1 ((r + 2 * η - ‖x‖) / η)) * max 0 (min 1 ((‖x‖ - (r - η)) / η))
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x => le_max_left _ _
  have hψ_le_one : ∀ x, ψ x ≤ 1 := by
    intro x
    exact max_le (by norm_num) (min_le_left _ _)
  have hψ_one : ∀ x, ‖x‖ ≤ r → ψ x = 1 := by
    intro x hx
    have hge : (1 : ℝ) ≤ (r + η - ‖x‖) / η := by
      rw [le_div_iff₀ hη_pos]
      linarith
    have hmin : min 1 ((r + η - ‖x‖) / η) = 1 := min_eq_left hge
    simp [ψ, hmin]
  have hψ_zero_high : ∀ x, r + η ≤ ‖x‖ → ψ x = 0 := by
    intro x hx
    have hnum : r + η - ‖x‖ ≤ 0 := by linarith
    have hdiv : (r + η - ‖x‖) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hη_pos.le
    have hmin : min 1 ((r + η - ‖x‖) / η) = (r + η - ‖x‖) / η :=
      min_eq_right (hdiv.trans zero_le_one)
    rw [show ψ x = max 0 ((r + η - ‖x‖) / η) by simp [ψ, hmin], max_eq_left hdiv]
  have hψ_supp : HasCompactSupport ψ := by
    have hsub : Function.support ψ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + η) := by
      intro x hx
      simp only [Function.mem_support] at hx
      have hlt : ‖x‖ < r + η := by
        by_contra hle
        exact hx (hψ_zero_high x (not_lt.mp hle))
      simpa [Metric.mem_closedBall] using hlt.le
    exact IsCompact.of_isClosed_subset (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + η))
      (isClosed_tsupport ψ) (closure_minimal hsub Metric.isClosed_closedBall)
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hφ_le_one : ∀ x, φ x ≤ 1 := by
    intro x
    have h1 : max 0 (min 1 ((r + 2 * η - ‖x‖) / η)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have h2 : max 0 (min 1 ((‖x‖ - (r - η)) / η)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have h2n : 0 ≤ max 0 (min 1 ((‖x‖ - (r - η)) / η)) := le_max_left _ _
    calc
      φ x = max 0 (min 1 ((r + 2 * η - ‖x‖) / η)) *
          max 0 (min 1 ((‖x‖ - (r - η)) / η)) := rfl
      _ ≤ 1 * 1 := mul_le_mul h1 h2 h2n zero_le_one
      _ = 1 := one_mul 1
  have hφ_one : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ r + η → φ x = 1 := by
    intro x hx1 hx2
    have hge1 : (1 : ℝ) ≤ (r + 2 * η - ‖x‖) / η := by
      rw [le_div_iff₀ hη_pos]
      linarith
    have hge2 : (1 : ℝ) ≤ (‖x‖ - (r - η)) / η := by
      rw [le_div_iff₀ hη_pos]
      linarith
    have h1 : max 0 (min 1 ((r + 2 * η - ‖x‖) / η)) = 1 := by
      rw [min_eq_left hge1]
      simp
    have h2 : max 0 (min 1 ((‖x‖ - (r - η)) / η)) = 1 := by
      rw [min_eq_left hge2]
      simp
    simp [φ, h1, h2]
  have hφ_zero_low : ∀ x, ‖x‖ ≤ r - η → φ x = 0 := by
    intro x hx
    have hnum : ‖x‖ - (r - η) ≤ 0 := by linarith
    have hdiv : (‖x‖ - (r - η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hη_pos.le
    have hmin : min 1 ((‖x‖ - (r - η)) / η) = (‖x‖ - (r - η)) / η :=
      min_eq_right (hdiv.trans zero_le_one)
    have h2 : max 0 (min 1 ((‖x‖ - (r - η)) / η)) = 0 := by
      rw [hmin, max_eq_left hdiv]
    simp [φ, h2]
  have hφ_zero_high : ∀ x, r + 2 * η ≤ ‖x‖ → φ x = 0 := by
    intro x hx
    have hnum : r + 2 * η - ‖x‖ ≤ 0 := by linarith
    have hdiv : (r + 2 * η - ‖x‖) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hη_pos.le
    have hmin : min 1 ((r + 2 * η - ‖x‖) / η) = (r + 2 * η - ‖x‖) / η :=
      min_eq_right (hdiv.trans zero_le_one)
    have h1 : max 0 (min 1 ((r + 2 * η - ‖x‖) / η)) = 0 := by
      rw [hmin, max_eq_left hdiv]
    simp [φ, h1]
  have hφ_zero_near0 : ∀ᶠ x in 𝓝 0, φ x = 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨r - η, by linarith, fun x hx => ?_⟩
    have hxlt : ‖x‖ < r - η := by simpa using hx
    exact hφ_zero_low x hxlt.le
  have hφ_supp : HasCompactSupport φ := by
    have hsub : Function.support φ ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + 2 * η) := by
      intro x hx
      simp only [Function.mem_support] at hx
      have hlt : ‖x‖ < r + 2 * η := by
        by_contra hle
        exact hx (hφ_zero_high x (not_lt.mp hle))
      simpa [Metric.mem_closedBall] using hlt.le
    exact IsCompact.of_isClosed_subset
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + 2 * η))
      (isClosed_tsupport φ) (closure_minimal hsub Metric.isClosed_closedBall)
  have hψc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (ψ x : ℂ)) :=
    Complex.continuous_ofReal.comp hψ_cont
  have hψg_cont : Continuous (fun x => (ψ x : ℂ) * g x) := hψc_cont.mul hg_cont
  have hψg_supp : HasCompactSupport (fun x => ψ x * g x) := by
    have hsub : Function.support (fun x => ψ x * g x) ⊆ Function.support g := by
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro hgx
      exact hx (by simp [hgx])
    exact IsCompact.of_isClosed_subset hg_supp (isClosed_tsupport _) (closure_mono hsub)
  have hψg_zero : ∀ᶠ x in 𝓝 0, ψ x * g x = 0 :=
    hg_zero.mono fun x hx => by simp [hx]
  have hJ_conv : Tendsto (fun n => ∫ x, ψ x * g x ∂ν n) atTop
      (𝓝 (∫ x, ψ x * g x ∂ν₀)) :=
    tendsto_integral_continuous_compact_vanishing_complex hν hν₀ hv
      hψg_cont hψg_supp hψg_zero
  have hφ_conv : Tendsto (fun n => ∫ x, φ x ∂ν n) atTop (𝓝 (∫ x, φ x ∂ν₀)) :=
    tendsto_integral_continuous_compact_vanishing_real hν hν₀ hv
      hφ_cont hφ_supp hφ_zero_near0
  have hφ_le_S : ∀ x, φ x ≤ S.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact hφ_le_one x
    · rw [Set.indicator_of_notMem hx]
      by_cases hlow : r - η ≤ ‖x‖
      · have hhigh : r + 2 * η < ‖x‖ := by
          by_contra hle
          exact hx ⟨hlow, not_lt.mp hle⟩
        exact (hφ_zero_high x hhigh.le).le
      · exact (hφ_zero_low x (le_of_not_ge hlow)).le
  have hφ_ν0_le : ∫ x, φ x ∂ν₀ ≤ ν₀.real S :=
    integral_le_measureReal_of_continuous hν₀ hφ_cont hφ_supp hφ_zero_near0
      hφ_nonneg hS_meas (hST_fin ν₀ hν₀) hφ_le_S
  have hφ_ν0_lt : ∫ x, φ x ∂ν₀ < 2 * δ := by
    linarith [hφ_ν0_le, hS_small, hδ_pos]
  have hφ_ev : ∀ᶠ n in atTop, ∫ x, φ x ∂ν n < 2 * δ :=
    hφ_conv.eventually (Iio_mem_nhds hφ_ν0_lt)
  have hJ_ev : ∀ᶠ n in atTop, dist (∫ x, ψ x * g x ∂ν n) (∫ x, ψ x * g x ∂ν₀) < ε / 4 :=
    hJ_conv.eventually (Metric.ball_mem_nhds _ (by positivity))
  have h_diff_bound : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ‖(∫ x, Ar.indicator (fun x => g x) x ∂μ) - ∫ x, ψ x * g x ∂μ‖ ≤ M * μ.real T := by
    intro μ hμ
    have hAμ := hA_int μ hμ
    have hψg_μ : Integrable (fun x => ψ x * g x) μ :=
      integrable_of_continuous_hasCompactSupport_vanishing hμ hψg_cont hψg_supp hψg_zero
    have hdiff : (∫ x, Ar.indicator (fun x => g x) x ∂μ) - ∫ x, ψ x * g x ∂μ =
        ∫ x, (Ar.indicator (fun x => g x) x - ψ x * g x) ∂μ :=
      (integral_sub hAμ hψg_μ).symm
    rw [hdiff]
    have hnorm_int : Integrable
        (fun x => ‖Ar.indicator (fun x => g x) x - ψ x * g x‖) μ :=
      (hAμ.sub hψg_μ).norm
    have hpoint : ∀ x, ‖Ar.indicator (fun x => g x) x - ψ x * g x‖ ≤
        M * T.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hxT : x ∈ T
      · rw [Set.indicator_of_mem hxT (fun _ => (1 : ℝ))]
        by_cases hxleq : ‖x‖ ≤ r
        · rw [Set.indicator_of_mem (show x ∈ Ar from hxleq) (fun x => g x), hψ_one x hxleq]
          simp [hM_nonneg]
        · have hxge : r < ‖x‖ := not_le.mp hxleq
          rw [Set.indicator_of_notMem (show x ∉ Ar from not_le.mpr hxge) (fun x => g x),
            zero_sub, norm_neg]
          have hψabs : ‖((ψ x : ℝ) : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg x)]
            exact hψ_le_one x
          calc
            ‖((ψ x : ℝ) : ℂ) * g x‖ = ‖((ψ x : ℝ) : ℂ)‖ * ‖g x‖ := norm_mul _ _
            _ ≤ 1 * M := mul_le_mul hψabs (hM_bound x) (norm_nonneg _) zero_le_one
            _ = M * 1 := by ring
      · rw [Set.indicator_of_notMem hxT (fun _ => (1 : ℝ))]
        have hdiff_zero : Ar.indicator (fun x => g x) x - ψ x * g x = 0 := by
          by_cases hxleq : ‖x‖ ≤ r
          · rw [Set.indicator_of_mem (show x ∈ Ar from hxleq) (fun x => g x), hψ_one x hxleq]
            simp
          · have hxge : r < ‖x‖ := not_le.mp hxleq
            have hxgt : r + η < ‖x‖ := by
              by_contra hle
              exact hxT ⟨hxge.le, not_lt.mp hle⟩
            rw [Set.indicator_of_notMem (show x ∉ Ar from not_le.mpr hxge) (fun x => g x),
              hψ_zero_high x hxgt.le]
            simp
        rw [hdiff_zero, norm_zero, mul_zero]
    have hnonneg : ∀ x, 0 ≤ ‖Ar.indicator (fun x => g x) x - ψ x * g x‖ :=
      fun x => norm_nonneg _
    have hbound_int : ∫ x, ‖Ar.indicator (fun x => g x) x - ψ x * g x‖ ∂μ ≤
        M * μ.real T :=
      integral_le_const_mul_measureReal_of_bound hnorm_int hnonneg hT_meas
        (hTT_fin μ hμ) hM_nonneg hpoint
    exact (norm_integral_le_integral_norm _).trans hbound_int
  have hT_le_φ : ∀ n, (ν n).real T ≤ ∫ x, φ x ∂ν n := by
    intro n
    refine measureReal_le_integral_of_continuous (hν n) hφ_cont hφ_supp hφ_zero_near0
      hφ_nonneg hT_meas ?_
    intro x hx
    exact (hφ_one x hx.1 hx.2).ge
  have hT_ν0_le : ν₀.real T ≤ ν₀.real S := by
    refine measureReal_mono ?_ (hST_fin ν₀ hν₀)
    intro x hx
    exact ⟨by linarith [hx.1, hη_pos], by linarith [hx.2, hη_pos]⟩
  have hJ0_I0 : ‖(∫ x, ψ x * g x ∂ν₀) - (∫ x, Ar.indicator (fun x => g x) x ∂ν₀)‖ ≤
      M * δ := by
    rw [norm_sub_rev]
    have h0 := h_diff_bound ν₀ hν₀
    have hle : M * ν₀.real T ≤ M * δ := by
      exact mul_le_mul_of_nonneg_left (hT_ν0_le.trans hS_small.le) hM_nonneg
    exact h0.trans hle
  have hcomb : ∀ᶠ n in atTop, (∫ x, φ x ∂ν n < 2 * δ) ∧
      dist (∫ x, ψ x * g x ∂ν n) (∫ x, ψ x * g x ∂ν₀) < ε / 4 :=
    hφ_ev.and hJ_ev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcomb
  refine ⟨N, fun n hn => ?_⟩
  have hφn := (hN n hn).1
  have hJn := (hN n hn).2
  have hTsmall : (ν n).real T < 2 * δ := lt_of_le_of_lt (hT_le_φ n) hφn
  have hInJn := h_diff_bound (ν n) (hν n)
  have hInJn_le : ‖(∫ x, Ar.indicator (fun x => g x) x ∂ν n) -
      ∫ x, ψ x * g x ∂ν n‖ ≤ M * (2 * δ) :=
    hInJn.trans (mul_le_mul_of_nonneg_left hTsmall.le hM_nonneg)
  have hM2δ : M * (2 * δ) ≤ ε / 4 := by nlinarith [hMδ_le]
  have hIn_I0 : ‖(∫ x, Ar.indicator (fun x => g x) x ∂ν n) -
      (∫ x, Ar.indicator (fun x => g x) x ∂ν₀)‖ < ε := by
    set In : ℂ := ∫ x, Ar.indicator (fun x => g x) x ∂ν n
    set I0 : ℂ := ∫ x, Ar.indicator (fun x => g x) x ∂ν₀
    set Jn : ℂ := ∫ x, ψ x * g x ∂ν n
    set J0 : ℂ := ∫ x, ψ x * g x ∂ν₀
    have hsplit : In - I0 = (In - Jn) + (Jn - J0) + (J0 - I0) := by ring
    rw [hsplit]
    calc
      ‖(In - Jn) + (Jn - J0) + (J0 - I0)‖ ≤ ‖In - Jn‖ + ‖Jn - J0‖ + ‖J0 - I0‖ := by
        calc
          ‖(In - Jn) + (Jn - J0) + (J0 - I0)‖
              ≤ ‖(In - Jn) + (Jn - J0)‖ + ‖J0 - I0‖ := norm_add_le _ _
          _ ≤ (‖In - Jn‖ + ‖Jn - J0‖) + ‖J0 - I0‖ := by
            gcongr
            exact norm_add_le _ _
          _ = ‖In - Jn‖ + ‖Jn - J0‖ + ‖J0 - I0‖ := by ring
      _ < ε := by
        have h1 : ‖In - Jn‖ ≤ M * (2 * δ) := by simpa [In, Jn] using hInJn_le
        have h2 : ‖Jn - J0‖ < ε / 4 := by simpa [Jn, J0, dist_eq_norm] using hJn
        have h3 : ‖J0 - I0‖ ≤ M * δ := by simpa [J0, I0] using hJ0_I0
        linarith [h1, h2, h3, hM2δ, hMδ_le, hε]
  simpa [dist_eq_norm] using hIn_I0

/-- If `ENNReal.ofReal (a n)` tends to `ENNReal.ofReal a` and the real numbers are nonnegative,
then `a n` tends to `a`. -/
private lemma tendsto_real_of_tendsto_ofReal {a : ℕ → ℝ} {a₀ : ℝ} (ha : ∀ n, 0 ≤ a n)
    (ha₀ : 0 ≤ a₀)
    (h : Tendsto (fun n => ENNReal.ofReal (a n)) atTop (𝓝 (ENNReal.ofReal a₀))) :
    Tendsto a atTop (𝓝 a₀) := by
  have hcomp := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  have hn : ∀ n, (ENNReal.ofReal (a n)).toReal = a n := fun n => ENNReal.toReal_ofReal (ha n)
  have h0 : (ENNReal.ofReal a₀).toReal = a₀ := ENNReal.toReal_ofReal ha₀
  simpa [Function.comp_def, hn, h0] using hcomp

/-- If a nonnegative integrable function is at least `1` on a measurable set, the real measure of
that set is bounded by its integral. -/
private lemma measureReal_le_integral_of_nonneg
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_int : Integrable φ μ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hge : ∀ x ∈ s, 1 ≤ φ x) :
    μ.real s ≤ ∫ x, φ x ∂μ := by
  have hof := ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nonneg)
  have hlin : μ s ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂μ := by
    rw [← lintegral_indicator_one hs]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      simpa using ENNReal.ofReal_le_ofReal (hge x hx)
    · rw [Set.indicator_of_notMem hx]
      positivity
  calc
    μ.real s = (μ s).toReal := rfl
    _ ≤ (∫⁻ x, ENNReal.ofReal (φ x) ∂μ).toReal := by
      exact ENNReal.toReal_mono (by rw [← hof]; exact ENNReal.ofReal_ne_top) hlin
    _ = (ENNReal.ofReal (∫ x, φ x ∂μ)).toReal := by rw [hof]
    _ = ∫ x, φ x ∂μ := ENNReal.toReal_ofReal (integral_nonneg hφ_nonneg)

/-- For a single Lévy measure, the real measure of the complement of a large ball tends to zero. -/
private lemma exists_tail_measureReal_lt {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ.IsLevyMeasure) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, μ.real {x | R < ‖x‖} < δ := by
  set s : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k => {x | (k : ℝ) + 1 < ‖x‖} with hs_def
  have hs_meas : ∀ k, MeasurableSet (s k) := fun k =>
    measurableSet_lt measurable_const continuous_norm.measurable
  have hs_anti : Antitone s := by
    intro i j hij x hx
    have : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hij
    exact lt_of_le_of_lt this hx
  have hs_fin0 : μ (s 0) ≠ ⊤ := by
    have hsub : s 0 ⊆ {x : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖x‖} := by
      intro x hx
      have hx' : (0 : ℝ) + 1 < ‖x‖ := by simpa [s] using hx
      simpa using hx'.le
    exact (lt_of_le_of_lt (measure_mono hsub) (measure_norm_ge_lt_top hμ one_pos)).ne
  have hs_inter : (⋂ k, s k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    have h : (⌈‖x‖⌉₊ : ℝ) + 1 < ‖x‖ := by
      have hmem := hx ⌈‖x‖⌉₊
      simpa [s] using hmem
    have hle : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil ‖x‖
    linarith
  have hconv_enn : Tendsto (fun k : ℕ => μ (s k)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
      (fun k => (hs_meas k).nullMeasurableSet) hs_anti ⟨0, hs_fin0⟩
    simpa [Function.comp_def, hs_inter] using h
  have hconv_real : Tendsto (fun k : ℕ => μ.real (s k)) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hconv_enn
    simpa [Function.comp_def, measureReal_def] using hcomp
  have hev : ∀ᶠ k in atTop, μ.real (s k) < δ := hconv_real.eventually (Iio_mem_nhds hδ)
  obtain ⟨k, hk⟩ := hev.exists
  refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
  simpa [s] using hk

/-- Uniform tail bounds for a family of Lévy measures with uniformly bounded second moments and
punctured vague convergence to a Lévy measure. -/
private lemma exists_uniform_tail_bound
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured ν atTop ν₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ν₀.real {x | R < ‖x‖} ≤ δ ∧ ∀ n, (ν n).real {x | R < ‖x‖} ≤ δ := by
  -- first a single large radius `R₀ ≥ 1` makes the limiting tail small
  obtain ⟨R₀, hR₀_pos, hR₀_tail⟩ := exists_tail_measureReal_lt hν₀ (by linarith : 0 < δ / 4)
  set R : ℝ := max R₀ 1 with hR_def
  have hR_pos : 0 < R := by positivity
  have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hR_geR₀ : R₀ ≤ R := le_max_left _ _
  have htail_fin : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (R' : ℝ), μ.IsLevyMeasure →
      0 < R' → μ {x | R' < ‖x‖} ≠ ⊤ := by
    intro μ R' hμ hR'
    have hsub : {x : EuclideanSpace ℝ (Fin d) | R' < ‖x‖} ⊆ {x | R' ≤ ‖x‖} :=
      fun x hx => le_of_lt (show R' < ‖x‖ from hx)
    exact (lt_of_le_of_lt (measure_mono hsub) (measure_norm_ge_lt_top hμ hR')).ne
  have hν₀_tail : ν₀.real {x | R < ‖x‖} ≤ δ / 4 := by
    refine (measureReal_mono ?_ (htail_fin ν₀ R₀ hν₀ hR₀_pos)).trans hR₀_tail.le
    intro x hx
    exact lt_of_le_of_lt hR_geR₀ hx
  let fR : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max 0 (min 1 ((‖x‖ - R) / R))
  have hfR_cont : Continuous fR := by fun_prop
  have hfR_nonneg : ∀ x, 0 ≤ fR x := fun x => le_max_left _ _
  have hfR_le_one : ∀ x, fR x ≤ 1 := fun x => max_le (by norm_num) (min_le_left _ _)
  have hfR_zero_low : ∀ x, ‖x‖ ≤ R → fR x = 0 := by
    intro x hx
    have hnum : ‖x‖ - R ≤ 0 := by linarith
    have hdiv : (‖x‖ - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hR_pos.le
    have hmin : min 1 ((‖x‖ - R) / R) = (‖x‖ - R) / R :=
      min_eq_right (hdiv.trans zero_le_one)
    rw [show fR x = max 0 ((‖x‖ - R) / R) by simp [fR, hmin], max_eq_left hdiv]
  have hfR_one_high : ∀ x, 2 * R ≤ ‖x‖ → fR x = 1 := by
    intro x hx
    have hge : (1 : ℝ) ≤ (‖x‖ - R) / R := by
      rw [le_div_iff₀ hR_pos]
      linarith
    have hmin : min 1 ((‖x‖ - R) / R) = 1 := min_eq_left hge
    simp [fR, hmin]
  have hfR_zero_near0 : ∀ᶠ x in 𝓝 0, fR x = 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨R, hR_pos, fun x hx => ?_⟩
    have hxlt : ‖x‖ < R := by simpa using hx
    exact hfR_zero_low x hxlt.le
  have hfR_cocomp : Tendsto fR (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    have hmem : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), (2 * R) < ‖x‖ := by
      refine Filter.eventually_of_mem
        (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R)).compl_mem_cocompact
        fun x hx => ?_
      have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R) := hx
      simpa [Metric.mem_closedBall] using hnot
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hmem] with x hx
    exact (hfR_one_high x hx.le).symm
  have htest : IsPuncturedTest fR :=
    ⟨hfR_cont, hfR_nonneg, hfR_zero_near0, ⟨1, hfR_cocomp⟩⟩
  have hfR_int : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure → Integrable fR μ := by
    intro μ hμ
    have hbase := integrable_min_norm_sq_of_isLevyMeasure hμ
    have hmeas : AEStronglyMeasurable fR μ := hfR_cont.aestronglyMeasurable
    refine Integrable.mono' hbase hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfR_nonneg x)]
    by_cases hx : ‖x‖ ≤ R
    · rw [hfR_zero_low x hx]
      exact le_min (sq_nonneg _) zero_le_one
    · have hx1 : 1 ≤ ‖x‖ := le_trans hR_ge1 (not_le.mp hx).le
      have hmin : min (‖x‖ ^ 2) 1 = 1 := min_eq_right (by nlinarith [norm_nonneg x])
      rw [hmin]
      exact hfR_le_one x
  have hfR_conv_lin : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (fR x) ∂ν n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (fR x) ∂ν₀)) := hv fR htest
  have hval : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ENNReal.ofReal (∫ x, fR x ∂μ) = ∫⁻ x, ENNReal.ofReal (fR x) ∂μ := by
    intro μ hμ
    exact ofReal_integral_eq_lintegral_ofReal (hfR_int μ hμ) (ae_of_all _ hfR_nonneg)
  have hfR_conv : Tendsto (fun n => ∫ x, fR x ∂ν n) atTop (𝓝 (∫ x, fR x ∂ν₀)) := by
    have h0 : Tendsto (fun n => ENNReal.ofReal (∫ x, fR x ∂ν n)) atTop
        (𝓝 (ENNReal.ofReal (∫ x, fR x ∂ν₀))) := by
      have hn : ∀ n, ∫⁻ x, ENNReal.ofReal (fR x) ∂ν n =
          ENNReal.ofReal (∫ x, fR x ∂ν n) := fun n => (hval (ν n) (hν n)).symm
      have hν0 : ∫⁻ x, ENNReal.ofReal (fR x) ∂ν₀ = ENNReal.ofReal (∫ x, fR x ∂ν₀) :=
        (hval ν₀ hν₀).symm
      simpa [hn, hν0] using hfR_conv_lin
    exact tendsto_real_of_tendsto_ofReal
      (fun n => integral_nonneg (μ := ν n) fun x => hfR_nonneg x)
      (integral_nonneg fun x => hfR_nonneg x) h0
  have hfR_le_ind : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ∫ x, fR x ∂μ ≤ μ.real {x | R < ‖x‖} := by
    intro μ hμ
    have hle : ∀ x, fR x ≤ {x | R < ‖x‖}.indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖}
      · rw [Set.indicator_of_mem hx]
        exact hfR_le_one x
      · rw [Set.indicator_of_notMem hx]
        exact (hfR_zero_low x (le_of_not_gt hx)).le
    have hfin : μ {x | R < ‖x‖} ≠ ⊤ := htail_fin μ R hμ hR_pos
    have hb := integral_le_const_mul_measureReal_of_bound (hfR_int μ hμ) hfR_nonneg
      (measurableSet_lt measurable_const continuous_norm.measurable) hfin (M := 1) zero_le_one
      (by intro x; simpa using hle x)
    simpa [one_mul] using hb
  have hR_tail_le : ∫ x, fR x ∂ν₀ ≤ δ / 4 := (hfR_le_ind ν₀ hν₀).trans hν₀_tail
  have hfR_ev : ∀ᶠ n in atTop, ∫ x, fR x ∂ν n < δ / 2 :=
    hfR_conv.eventually (Iio_mem_nhds (by linarith [hR_tail_le, hδ]))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfR_ev
  -- handle the finitely many initial indices by induction
  have hfin_initial : ∀ N : ℕ, ∃ R' > 0, ∀ n < N, (ν n).real {x | R' < ‖x‖} < δ := by
    intro N
    induction N with
    | zero => exact ⟨1, by norm_num, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ N ih =>
      obtain ⟨R', hR'pos, hR'⟩ := ih
      obtain ⟨R'', hR''pos, hR''⟩ := exists_tail_measureReal_lt (hν N) hδ
      refine ⟨max R' R'', lt_max_of_lt_right hR''pos, fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
      · refine lt_of_le_of_lt
          (measureReal_mono ?_ (htail_fin (ν n) R' (hν n) hR'pos)) (hR' n hlt)
        intro x hx
        have hx' : max R' R'' < ‖x‖ := hx
        exact lt_of_le_of_lt (le_max_left R' R'') hx'
      · subst n
        refine lt_of_le_of_lt
          (measureReal_mono ?_ (htail_fin (ν N) R'' (hν N) hR''pos)) hR''
        intro x hx
        have hx' : max R' R'' < ‖x‖ := hx
        exact lt_of_le_of_lt (le_max_right R' R'') hx'
  obtain ⟨R', hR'pos, hR'⟩ := hfin_initial N
  have hν₀_final : ν₀.real {x | max R' (2 * R) < ‖x‖} ≤ δ := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | max R' (2 * R) < ‖x‖} ⊆
        {x | R < ‖x‖} := by
      intro x hx
      have hx' : max R' (2 * R) < ‖x‖ := hx
      have hR2 : R ≤ 2 * R := by linarith [hR_pos]
      exact lt_of_le_of_lt (hR2.trans (le_max_right _ _)) hx'
    exact (measureReal_mono hsub (htail_fin ν₀ R hν₀ hR_pos)).trans
      (hν₀_tail.trans (by linarith [hδ]))
  refine ⟨max R' (2 * R), lt_max_of_lt_right (by positivity), hν₀_final, fun n => ?_⟩
  by_cases hn : n < N
  · have htail : (ν n).real {x | max R' (2 * R) < ‖x‖} ≤ (ν n).real {x | R' < ‖x‖} := by
      refine measureReal_mono ?_ (htail_fin (ν n) R' (hν n) hR'pos)
      intro x hx
      have hx' : max R' (2 * R) < ‖x‖ := hx
      exact lt_of_le_of_lt (le_max_left _ _) hx'
    exact htail.trans (hR' n hn).le
  · have hnge : N ≤ n := Nat.le_of_not_lt hn
    have hsmall : (ν n).real {x | 2 * R < ‖x‖} ≤ ∫ x, fR x ∂ν n := by
      refine measureReal_le_integral_of_nonneg (hfR_int (ν n) (hν n)) hfR_nonneg
        (measurableSet_lt measurable_const continuous_norm.measurable) ?_
      intro x hx
      have hx' : 2 * R < ‖x‖ := hx
      exact (hfR_one_high x hx'.le).ge
    have htail : (ν n).real {x | max R' (2 * R) < ‖x‖} ≤ (ν n).real {x | 2 * R < ‖x‖} := by
      refine measureReal_mono ?_ (htail_fin (ν n) (2 * R) (hν n) (by positivity))
      intro x hx
      have hx' : max R' (2 * R) < ‖x‖ := hx
      exact lt_of_le_of_lt (le_max_right _ _) hx'
    have hmid : (ν n).real {x | 2 * R < ‖x‖} ≤ δ := by
      have := lt_of_le_of_lt hsmall (hN n hnge)
      linarith
    exact htail.trans hmid

/-- The Lévy remainder as the continuous outer term plus the indicator of the ball times the
difference between the Taylor remainder and the outer term. -/
private lemma levyRemainder_eq_outer_add_indicator (h : ℝ) (u x : EuclideanSpace ℝ (Fin d)) :
    levyRemainder h u x =
      (cexp (⟪u, x⟫ * I) - 1) +
      {x | ‖x‖ ≤ h}.indicator
        (fun x => (cexp (⟪u, x⟫ * I) - 1 - (⟪u, x⟫ : ℂ) * I + (⟪u, x⟫ : ℂ) ^ 2 / 2) -
          (cexp (⟪u, x⟫ * I) - 1)) x := by
  unfold levyRemainder
  by_cases hx : ‖x‖ ≤ h
  · have hmem : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} := hx
    rw [Set.indicator_of_mem hmem (fun x => (⟪u, x⟫ : ℂ) * I - (⟪u, x⟫ : ℂ) ^ 2 / 2),
      Set.indicator_of_mem hmem (fun x => (cexp (⟪u, x⟫ * I) - 1 - (⟪u, x⟫ : ℂ) * I +
        (⟪u, x⟫ : ℂ) ^ 2 / 2) - (cexp (⟪u, x⟫ * I) - 1))]
    ring
  · have hmem : x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} := hx
    rw [Set.indicator_of_notMem hmem (fun x => (⟪u, x⟫ : ℂ) * I - (⟪u, x⟫ : ℂ) ^ 2 / 2),
      Set.indicator_of_notMem hmem (fun x => (cexp (⟪u, x⟫ * I) - 1 - (⟪u, x⟫ : ℂ) * I +
        (⟪u, x⟫ : ℂ) ^ 2 / 2) - (cexp (⟪u, x⟫ * I) - 1))]
    ring

/-- The uniform lintegral bound on `‖x‖² ∧ 1` gives the corresponding real integral bound. -/
private lemma integral_min_norm_sq_le_of_lintegral_le
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) {C : ℝ≥0}
    (hC : ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν ≤ C) :
    ∫ x, min (‖x‖ ^ 2) 1 ∂ν ≤ (C : ℝ) := by
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ min (‖x‖ ^ 2) 1 :=
    fun x => le_min (sq_nonneg _) zero_le_one
  have hof := ofReal_integral_eq_lintegral_ofReal (integrable_min_norm_sq_of_isLevyMeasure hν)
    (ae_of_all _ hnonneg)
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (min (‖x‖ ^ 2) 1)) =
      fun x => min (‖x‖ₑ ^ 2) 1 := by
    funext x
    rw [enorm_eq_ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  rw [hfun] at hof
  have hreal_eq : (∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν).toReal = ∫ x, min (‖x‖ ^ 2) 1 ∂ν := by
    rw [← hof, ENNReal.toReal_ofReal (integral_nonneg hnonneg)]
  rw [← hreal_eq]
  exact ENNReal.toReal_mono (by simp : (C : ℝ≥0∞) ≠ ⊤) hC

/-- [kallenberg2021], Theorem 7.7: convergence of the integrals of the Taylor remainder under
punctured vague convergence, a uniform second-moment bound and no boundary mass. -/
theorem tendsto_integral_levyRemainder {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    {C : ℝ≥0} (hC : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν n ≤ C) (hv : TendstoPunctured ν atTop ν₀)
    {h : ℝ} (hh : 0 < h) (hsphere : ν₀ {x | ‖x‖ = h} = 0) (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ∫ x, levyRemainder h u x ∂ν n) atTop (𝓝 (∫ x, levyRemainder h u x ∂ν₀)) := by
  set C₀ : ℝ := ∫ x, min (‖x‖ ^ 2) 1 ∂ν₀ with hC₀_def
  have hC₀_nonneg : 0 ≤ C₀ := integral_nonneg fun x => le_min (sq_nonneg _) zero_le_one
  have hC_n : ∀ n, ∫ x, min (‖x‖ ^ 2) 1 ∂ν n ≤ (C : ℝ) := fun n =>
    integral_min_norm_sq_le_of_lintegral_le (hν n) (hC n)
  have hC₀_le : ∫ x, min (‖x‖ ^ 2) 1 ∂ν₀ ≤ C₀ := le_rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose the small radius δ
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ ≤ h ∧ δ ≤ 1 ∧ ‖u‖ * δ ≤ 1 ∧
      ‖u‖ ^ 3 * δ * (C : ℝ) ≤ ε / 8 ∧ ‖u‖ ^ 3 * δ * C₀ ≤ ε / 8 := by
    let d1 : ℝ := h
    let d2 : ℝ := 1
    let d3 : ℝ := 1 / (‖u‖ + 1)
    let d4 : ℝ := ε / (8 * (‖u‖ ^ 3 * (C : ℝ) + 1))
    let d5 : ℝ := ε / (8 * (‖u‖ ^ 3 * C₀ + 1))
    have hd1 : 0 < d1 := hh
    have hd2 : 0 < d2 := one_pos
    have hd3 : 0 < d3 := by positivity
    have hd4 : 0 < d4 := by positivity
    have hd5 : 0 < d5 := by positivity
    set δ : ℝ := min (min d1 d2) (min d3 (min d4 d5)) with hδ_def
    have hδ_pos : 0 < δ := by
      rw [hδ_def]
      exact lt_min (lt_min hd1 hd2) (lt_min hd3 (lt_min hd4 hd5))
    have hδ_d1 : δ ≤ d1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_d2 : δ ≤ d2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_d3 : δ ≤ d3 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_d4 : δ ≤ d4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hδ_d5 : δ ≤ d5 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    refine ⟨δ, hδ_pos, hδ_d1, hδ_d2, ?_, ?_, ?_⟩
    · have hcalc : ‖u‖ * d3 ≤ 1 := by
        rw [show d3 = 1 / (‖u‖ + 1) by rfl]
        rw [mul_one_div]
        exact (div_le_one (by positivity)).mpr (by linarith [norm_nonneg u])
      exact (mul_le_mul_of_nonneg_left hδ_d3 (norm_nonneg u)).trans hcalc
    · have hA : 0 ≤ ‖u‖ ^ 3 * (C : ℝ) := by positivity
      have hfrac : ‖u‖ ^ 3 * d4 * (C : ℝ) ≤ ε / 8 := by
        rw [show d4 = ε / (8 * (‖u‖ ^ 3 * (C : ℝ) + 1)) by rfl]
        have hden : 0 < 8 * (‖u‖ ^ 3 * (C : ℝ) + 1) := by positivity
        have hb : (‖u‖ ^ 3 * (C : ℝ)) / (8 * (‖u‖ ^ 3 * (C : ℝ) + 1)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ hden (by norm_num)]
          nlinarith [hA]
        calc
          ‖u‖ ^ 3 * (ε / (8 * (‖u‖ ^ 3 * (C : ℝ) + 1))) * (C : ℝ)
              = ((‖u‖ ^ 3 * (C : ℝ)) / (8 * (‖u‖ ^ 3 * (C : ℝ) + 1))) * ε := by
                field_simp [ne_of_gt hden]
          _ ≤ (1 / 8) * ε := mul_le_mul_of_nonneg_right hb hε.le
          _ = ε / 8 := by ring
      have h1 : ‖u‖ ^ 3 * δ ≤ ‖u‖ ^ 3 * d4 :=
        mul_le_mul_of_nonneg_left hδ_d4 (by positivity)
      have h2 : ‖u‖ ^ 3 * δ * (C : ℝ) ≤ ‖u‖ ^ 3 * d4 * (C : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      exact h2.trans hfrac
    · have hA : 0 ≤ ‖u‖ ^ 3 * C₀ := by positivity
      have hfrac : ‖u‖ ^ 3 * d5 * C₀ ≤ ε / 8 := by
        rw [show d5 = ε / (8 * (‖u‖ ^ 3 * C₀ + 1)) by rfl]
        have hden : 0 < 8 * (‖u‖ ^ 3 * C₀ + 1) := by positivity
        have hb : (‖u‖ ^ 3 * C₀) / (8 * (‖u‖ ^ 3 * C₀ + 1)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ hden (by norm_num)]
          nlinarith [hA]
        calc
          ‖u‖ ^ 3 * (ε / (8 * (‖u‖ ^ 3 * C₀ + 1))) * C₀
              = ((‖u‖ ^ 3 * C₀) / (8 * (‖u‖ ^ 3 * C₀ + 1))) * ε := by
                field_simp [ne_of_gt hden]
          _ ≤ (1 / 8) * ε := mul_le_mul_of_nonneg_right hb hε.le
          _ = ε / 8 := by ring
      have h1 : ‖u‖ ^ 3 * δ ≤ ‖u‖ ^ 3 * d5 :=
        mul_le_mul_of_nonneg_left hδ_d5 (by positivity)
      have h2 : ‖u‖ ^ 3 * δ * C₀ ≤ ‖u‖ ^ 3 * d5 * C₀ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      exact h2.trans hfrac
  obtain ⟨δ, hδ_pos, hδ_h, hδ_1, hδ_u, hδ_C, hδ_C0⟩ := hδ_exists
  -- choose the large cutoff radius R
  obtain ⟨R_tail, hRtail_pos, hRtail_ν0, hRtail_n⟩ :=
    exists_uniform_tail_bound hν hν₀ hv (by positivity : 0 < ε / 16)
  set R : ℝ := max (max R_tail h) 1 with hR_def
  have hR_ge_Rtail : R_tail ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hR_ge_h : h ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hR_ge_δ : δ ≤ R := hδ_h.trans hR_ge_h
  have htail_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have htail_fin : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      μ {x | R < ‖x‖} ≠ ⊤ := by
    intro μ hμ
    have hsub : {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} ⊆ {x | R ≤ ‖x‖} :=
      fun x hx => le_of_lt (show R < ‖x‖ from hx)
    exact (lt_of_le_of_lt (measure_mono hsub) (measure_norm_ge_lt_top hμ hR_pos)).ne
  have hR_tail_n : ∀ n, (ν n).real {x | R < ‖x‖} ≤ ε / 16 := by
    intro n
    refine (measureReal_mono ?_ ?_).trans (hRtail_n n)
    · intro x hx
      have hx' : R < ‖x‖ := hx
      exact lt_of_le_of_lt hR_ge_Rtail hx'
    · have hfin_tail : (ν n) {x : EuclideanSpace ℝ (Fin d) | R_tail < ‖x‖} ≠ ⊤ := by
        have hsub : {x : EuclideanSpace ℝ (Fin d) | R_tail < ‖x‖} ⊆ {x | R_tail ≤ ‖x‖} :=
          fun x hx => le_of_lt (show R_tail < ‖x‖ from hx)
        exact (lt_of_le_of_lt (measure_mono hsub)
          (measure_norm_ge_lt_top (hν n) hRtail_pos)).ne
      exact hfin_tail
  have hR_tail_ν0 : ν₀.real {x | R < ‖x‖} ≤ ε / 16 := by
    refine (measureReal_mono ?_ ?_).trans hRtail_ν0
    · intro x hx
      have hx' : R < ‖x‖ := hx
      exact lt_of_le_of_lt hR_ge_Rtail hx'
    · have hfin_tail : ν₀ {x : EuclideanSpace ℝ (Fin d) | R_tail < ‖x‖} ≠ ⊤ := by
        have hsub : {x : EuclideanSpace ℝ (Fin d) | R_tail < ‖x‖} ⊆ {x | R_tail ≤ ‖x‖} :=
          fun x hx => le_of_lt (show R_tail < ‖x‖ from hx)
        exact (lt_of_le_of_lt (measure_mono hsub)
          (measure_norm_ge_lt_top hν₀ hRtail_pos)).ne
      exact hfin_tail
  -- cutoffs around the origin and at infinity
  let χ_in : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max 0 (min 1 ((2 * ‖x‖ - δ) / δ))
  let χ_out : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max 0 (min 1 ((2 * R - ‖x‖) / R))
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ_in x * χ_out x
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_nonneg : ∀ x, 0 ≤ χ x := fun x =>
    mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hχ_le_one : ∀ x, χ x ≤ 1 := by
    intro x
    have h1 : max 0 (min 1 ((2 * ‖x‖ - δ) / δ)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have h2 : max 0 (min 1 ((2 * R - ‖x‖) / R)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have h2n : 0 ≤ max 0 (min 1 ((2 * R - ‖x‖) / R)) := le_max_left _ _
    calc
      χ x = max 0 (min 1 ((2 * ‖x‖ - δ) / δ)) * max 0 (min 1 ((2 * R - ‖x‖) / R)) := rfl
      _ ≤ 1 * 1 := mul_le_mul h1 h2 h2n zero_le_one
      _ = 1 := one_mul 1
  have hχ_zero_low : ∀ x, ‖x‖ ≤ δ / 2 → χ x = 0 := by
    intro x hx
    have hnum : 2 * ‖x‖ - δ ≤ 0 := by linarith
    have hdiv : (2 * ‖x‖ - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hδ_pos.le
    have hmin : min 1 ((2 * ‖x‖ - δ) / δ) = (2 * ‖x‖ - δ) / δ :=
      min_eq_right (hdiv.trans zero_le_one)
    have h1 : max 0 (min 1 ((2 * ‖x‖ - δ) / δ)) = 0 := by
      rw [hmin, max_eq_left hdiv]
    simp [χ, χ_in, h1]
  have hχ_one_mid : ∀ x, δ ≤ ‖x‖ → ‖x‖ ≤ R → χ x = 1 := by
    intro x hx1 hx2
    have hge1 : (1 : ℝ) ≤ (2 * ‖x‖ - δ) / δ := by
      rw [le_div_iff₀ hδ_pos]
      linarith
    have hge2 : (1 : ℝ) ≤ (2 * R - ‖x‖) / R := by
      rw [le_div_iff₀ hR_pos]
      linarith
    have h1 : max 0 (min 1 ((2 * ‖x‖ - δ) / δ)) = 1 := by
      rw [min_eq_left hge1]
      simp
    have h2 : max 0 (min 1 ((2 * R - ‖x‖) / R)) = 1 := by
      rw [min_eq_left hge2]
      simp
    simp [χ, χ_in, χ_out, h1, h2]
  have hχ_zero_high : ∀ x, 2 * R ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    have hnum : 2 * R - ‖x‖ ≤ 0 := by linarith
    have hdiv : (2 * R - ‖x‖) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hR_pos.le
    have hmin : min 1 ((2 * R - ‖x‖) / R) = (2 * R - ‖x‖) / R :=
      min_eq_right (hdiv.trans zero_le_one)
    have h2 : max 0 (min 1 ((2 * R - ‖x‖) / R)) = 0 := by
      rw [hmin, max_eq_left hdiv]
    simp [χ, χ_out, h2]
  have hχ_supp : HasCompactSupport χ := by
    have hsub : Function.support χ ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R) := by
      intro x hx
      simp only [Function.mem_support] at hx
      have hlt : ‖x‖ < 2 * R := by
        by_contra hle
        exact hx (hχ_zero_high x (not_lt.mp hle))
      simpa [Metric.mem_closedBall] using hlt.le
    exact IsCompact.of_isClosed_subset
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R))
      (isClosed_tsupport χ) (closure_minimal hsub Metric.isClosed_closedBall)
  have hχ_zero_near0 : ∀ᶠ x in 𝓝 0, χ x = 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨δ / 2, by positivity, fun x hx => ?_⟩
    have hxlt : ‖x‖ < δ / 2 := by simpa using hx
    exact hχ_zero_low x hxlt.le
  -- inner product bounds for the small ball
  have hsmall_cubic : ∀ x, ‖x‖ ≤ δ → ‖levyRemainder h u x‖ ≤
      ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1 := by
    intro x hxδ
    have hxh : ‖x‖ ≤ h := hxδ.trans hδ_h
    have hxu : ‖u‖ * ‖x‖ ≤ 1 := by
      calc
        ‖u‖ * ‖x‖ ≤ ‖u‖ * δ := mul_le_mul_of_nonneg_left hxδ (norm_nonneg u)
        _ ≤ 1 := hδ_u
    have hcub := norm_levyRemainder_le_cubic h u x hxh hxu
    have hx1 : ‖x‖ ≤ 1 := hxδ.trans hδ_1
    have hmin : min (‖x‖ ^ 2) 1 = ‖x‖ ^ 2 := min_eq_left (pow_le_one₀ (norm_nonneg x) hx1)
    have hx3 : ‖x‖ ^ 3 ≤ δ * min (‖x‖ ^ 2) 1 := by
      rw [hmin]
      have hnn := norm_nonneg x
      have hcalc : ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ := by ring
      rw [hcalc]
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hxδ (sq_nonneg ‖x‖)
    calc
      ‖levyRemainder h u x‖ ≤ ‖u‖ ^ 3 * ‖x‖ ^ 3 := hcub
      _ ≤ ‖u‖ ^ 3 * (δ * min (‖x‖ ^ 2) 1) :=
        mul_le_mul_of_nonneg_left hx3 (by positivity)
      _ = ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1 := by ring
  -- bound the difference between the full integral and the cut-off integral
  have hI_J_bound : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (Cμ : ℝ), μ.IsLevyMeasure →
      μ.real {x | R < ‖x‖} ≤ ε / 16 →
      ∫ x, min (‖x‖ ^ 2) 1 ∂μ ≤ Cμ →
      ‖(∫ x, levyRemainder h u x ∂μ) -
        ∫ x, (χ x : ℂ) * levyRemainder h u x ∂μ‖ ≤ ‖u‖ ^ 3 * δ * Cμ + ε / 8 := by
    intro μ Cμ hμ hμtail hμC
    have hRμ : Integrable (levyRemainder h u) μ := integrable_levyRemainder h hh u hμ
    have hχRμ : Integrable (fun x => (χ x : ℂ) * levyRemainder h u x) μ := by
      have hχc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (χ x : ℂ)) :=
        Complex.continuous_ofReal.comp hχ_cont
      have hmeas : AEStronglyMeasurable
          (fun x => (χ x : ℂ) * levyRemainder h u x) μ :=
        hχc_cont.aestronglyMeasurable.mul hRμ.aestronglyMeasurable
      refine Integrable.mono' hRμ.norm hmeas (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x)]
      calc
        χ x * ‖levyRemainder h u x‖ ≤ 1 * ‖levyRemainder h u x‖ :=
          mul_le_mul_of_nonneg_right (hχ_le_one x) (norm_nonneg _)
        _ = ‖levyRemainder h u x‖ := one_mul _
    have hdiff : (∫ x, levyRemainder h u x ∂μ) -
        ∫ x, (χ x : ℂ) * levyRemainder h u x ∂μ =
        ∫ x, ((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x ∂μ := by
      rw [← integral_sub hRμ hχRμ]
      congr 1
      funext x
      ring
    rw [hdiff]
    have hcoef : ∀ x, ‖(1 : ℂ) - (χ x : ℂ)‖ ≤ 1 := by
      intro x
      have hcast : (1 : ℂ) - (χ x : ℂ) = ((1 - χ x : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hχ_nonneg x, hχ_le_one x]
    let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1 +
      {x | R < ‖x‖}.indicator (fun _ => (2 : ℝ)) x
    have hpoint : ∀ x, ‖((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x‖ ≤ G x := by
      intro x
      by_cases hxδ : ‖x‖ ≤ δ
      · have hfirst : ‖levyRemainder h u x‖ ≤ ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1 :=
          hsmall_cubic x hxδ
        have htail_zero : {x | R < ‖x‖}.indicator (fun _ => (2 : ℝ)) x = 0 := by
          have hxnot : x ∉ {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} := by
            simp only [Set.mem_ofPred_eq, not_lt]
            exact hxδ.trans hR_ge_δ
          simp [Set.indicator, hxnot]
        calc
          ‖((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x‖
              = ‖(1 : ℂ) - (χ x : ℂ)‖ * ‖levyRemainder h u x‖ := norm_mul _ _
          _ ≤ 1 * (‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1) :=
            mul_le_mul (hcoef x) hfirst (norm_nonneg _) zero_le_one
          _ ≤ G x := by
            have hGx : G x = ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1 := by simp [G, htail_zero]
            rw [hGx, one_mul]
      · have hxgtδ : δ < ‖x‖ := not_le.mp hxδ
        by_cases hxR : ‖x‖ ≤ R
        · have hχ1 : χ x = 1 := hχ_one_mid x hxgtδ.le hxR
          have htail_zero : {x | R < ‖x‖}.indicator (fun _ => (2 : ℝ)) x = 0 := by
            have hxnot : x ∉ {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} := by
              simp only [Set.mem_ofPred_eq, not_lt]
              exact hxR
            simp [Set.indicator, hxnot]
          have hfirst_nonneg : 0 ≤ ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1 := by positivity
          calc
            ‖((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x‖ = 0 := by simp [hχ1]
            _ ≤ G x := by
              simp only [G, htail_zero, add_zero]
              exact hfirst_nonneg
        · have hxgtR : R < ‖x‖ := not_le.mp hxR
          have htail_two : {x | R < ‖x‖}.indicator (fun _ => (2 : ℝ)) x = 2 := by
            have hxmem : x ∈ {x : EuclideanSpace ℝ (Fin d) | R < ‖x‖} := hxgtR
            simp [Set.indicator, hxmem]
          have hnormR : ‖levyRemainder h u x‖ ≤ 2 := by
            have hxh : ¬ ‖x‖ ≤ h := by linarith [hxgtR, hR_ge_h]
            have hR_eq : levyRemainder h u x = cexp (⟪u, x⟫ * I) - 1 := by
              unfold levyRemainder
              rw [Set.indicator_of_notMem (show x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
                from hxh) (fun x => (⟪u, x⟫ : ℂ) * I - (⟪u, x⟫ : ℂ) ^ 2 / 2)]
              ring
            rw [hR_eq]
            have hexp : ‖cexp ((⟪u, x⟫ : ℝ) * I)‖ = 1 := by
              simp [Complex.norm_exp_ofReal_mul_I]
            calc
              ‖cexp (⟪u, x⟫ * I) - 1‖ ≤ ‖cexp (⟪u, x⟫ * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [hexp, norm_one]; norm_num
          calc
            ‖((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x‖
                = ‖(1 : ℂ) - (χ x : ℂ)‖ * ‖levyRemainder h u x‖ := norm_mul _ _
            _ ≤ 1 * 2 := mul_le_mul (hcoef x) hnormR (norm_nonneg _) zero_le_one
            _ ≤ G x := by
              simp only [G, htail_two]
              have hfirst_nonneg : 0 ≤ ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1 := by positivity
              linarith
    have hmin_int := integrable_min_norm_sq_of_isLevyMeasure hμ
    have hsum_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) => ‖u‖ ^ 3 * δ * min (‖x‖ ^ 2) 1) μ :=
      hmin_int.const_mul (‖u‖ ^ 3 * δ)
    have hind_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) => {x | R < ‖x‖}.indicator (fun _ => (2 : ℝ)) x) μ := by
      have hOn : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => (2 : ℝ)) {x | R < ‖x‖} μ :=
        integrableOn_const (htail_fin μ hμ)
      exact hOn.integrable_indicator htail_meas
    have hG_int : Integrable G μ := hsum_int.add hind_int
    have hnorm_int : Integrable
        (fun x => ‖((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x‖) μ := by
      have hRsub : ∀ x : EuclideanSpace ℝ (Fin d),
          levyRemainder h u x - (χ x : ℂ) * levyRemainder h u x =
            ((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x := fun x => by ring
      simpa [hRsub] using (hRμ.sub hχRμ).norm
    have hint_le : ∫ x, ‖((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x‖ ∂μ ≤
        ‖u‖ ^ 3 * δ * Cμ + ε / 8 := by
      have hmono : ∫ x, ‖((1 : ℂ) - (χ x : ℂ)) * levyRemainder h u x‖ ∂μ ≤ ∫ x, G x ∂μ :=
        integral_mono hnorm_int hG_int hpoint
      have hGval : ∫ x, G x ∂μ = ‖u‖ ^ 3 * δ * (∫ x, min (‖x‖ ^ 2) 1 ∂μ) +
          μ.real {x | R < ‖x‖} * 2 := by
        simp only [G]
        rw [integral_add hsum_int hind_int]
        congr 1
        · rw [integral_const_mul]
        · rw [integral_indicator_const (2 : ℝ) htail_meas]
          simp [smul_eq_mul, mul_comm]
      have hCμ_nonneg : 0 ≤ Cμ := by
        have hnn : 0 ≤ ∫ x, min (‖x‖ ^ 2) 1 ∂μ :=
          integral_nonneg fun x => le_min (sq_nonneg _) zero_le_one
        exact hnn.trans hμC
      have hfirst_le : ‖u‖ ^ 3 * δ * (∫ x, min (‖x‖ ^ 2) 1 ∂μ) ≤ ‖u‖ ^ 3 * δ * Cμ :=
        mul_le_mul_of_nonneg_left hμC (by positivity)
      have htail_le : μ.real {x | R < ‖x‖} * 2 ≤ ε / 8 := by linarith
      rw [hGval] at hmono
      linarith
    exact (norm_integral_le_integral_norm _).trans hint_le
  -- compactly supported pieces of the cut-off integral
  let R_out : EuclideanSpace ℝ (Fin d) → ℂ := fun x => cexp (⟪u, x⟫ * I) - 1
  let D : EuclideanSpace ℝ (Fin d) → ℂ := fun x =>
    (cexp (⟪u, x⟫ * I) - 1 - (⟪u, x⟫ : ℂ) * I + (⟪u, x⟫ : ℂ) ^ 2 / 2) -
      (cexp (⟪u, x⟫ * I) - 1)
  let g1 : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (χ x : ℂ) * R_out x
  let g2 : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (χ x : ℂ) * D x
  have hRout_cont : Continuous R_out := by fun_prop
  have hD_cont : Continuous D := by fun_prop
  have hg1_cont : Continuous g1 := by
    have hχc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (χ x : ℂ)) :=
      Complex.continuous_ofReal.comp hχ_cont
    exact hχc_cont.mul hRout_cont
  have hg2_cont : Continuous g2 := by
    have hχc_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (χ x : ℂ)) :=
      Complex.continuous_ofReal.comp hχ_cont
    exact hχc_cont.mul hD_cont
  have hχ_support_subset : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ), (∀ x, χ x = 0 → f x = 0) →
      HasCompactSupport f := by
    intro f hf
    have hsub : Function.support f ⊆ Function.support χ := by
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro hχx
      exact hx (hf x hχx)
    exact IsCompact.of_isClosed_subset hχ_supp (isClosed_tsupport f)
      (closure_mono hsub)
  have hg1_supp : HasCompactSupport g1 :=
    hχ_support_subset g1 fun x hx => by simp [g1, hx]
  have hg2_supp : HasCompactSupport g2 :=
    hχ_support_subset g2 fun x hx => by simp [g2, hx]
  have hg1_zero : ∀ᶠ x in 𝓝 0, g1 x = 0 :=
    hχ_zero_near0.mono fun x hx => by simp [g1, hx]
  have hg2_zero : ∀ᶠ x in 𝓝 0, g2 x = 0 :=
    hχ_zero_near0.mono fun x hx => by simp [g2, hx]
  have hJ_conv1 : Tendsto (fun n => ∫ x, g1 x ∂ν n) atTop (𝓝 (∫ x, g1 x ∂ν₀)) :=
    tendsto_integral_continuous_compact_vanishing_complex hν hν₀ hv
      hg1_cont hg1_supp hg1_zero
  have hJ_conv2 : Tendsto (fun n => ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x ∂ν n) atTop
      (𝓝 (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x ∂ν₀)) :=
    tendsto_integral_indicator_ball_mul_complex hν hν₀ hv hh hsphere
      hg2_cont hg2_supp hg2_zero
  have hJ_eq : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      ∫ x, (χ x : ℂ) * levyRemainder h u x ∂μ =
        ∫ x, g1 x ∂μ + ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x ∂μ := by
    intro μ hμ
    have hpoint : (fun x => (χ x : ℂ) * levyRemainder h u x) =
        fun x => g1 x + {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x := by
      funext x
      rw [levyRemainder_eq_outer_add_indicator h u x]
      by_cases hx : ‖x‖ ≤ h
      · have hmem : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} := hx
        have hL : {x | ‖x‖ ≤ h}.indicator
            (fun x => (cexp (⟪u, x⟫ * I) - 1 - (⟪u, x⟫ : ℂ) * I + (⟪u, x⟫ : ℂ) ^ 2 / 2) -
              (cexp (⟪u, x⟫ * I) - 1)) x =
            (cexp (⟪u, x⟫ * I) - 1 - (⟪u, x⟫ : ℂ) * I + (⟪u, x⟫ : ℂ) ^ 2 / 2) -
              (cexp (⟪u, x⟫ * I) - 1) :=
          Set.indicator_of_mem hmem _
        have hRHS : {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x = g2 x :=
          Set.indicator_of_mem hmem _
        rw [hL, hRHS]
        simp only [g1, g2, D]
        ring
      · have hnot : x ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} := hx
        have hL : {x | ‖x‖ ≤ h}.indicator
            (fun x => (cexp (⟪u, x⟫ * I) - 1 - (⟪u, x⟫ : ℂ) * I + (⟪u, x⟫ : ℂ) ^ 2 / 2) -
              (cexp (⟪u, x⟫ * I) - 1)) x = 0 :=
          Set.indicator_of_notMem hnot _
        have hRHS : {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x = 0 :=
          Set.indicator_of_notMem hnot _
        rw [hL, hRHS]
        simp only [g1]
        ring
    rw [hpoint]
    have hg1_int : Integrable g1 μ :=
      integrable_of_continuous_hasCompactSupport_vanishing hμ hg1_cont hg1_supp hg1_zero
    have hg2_int : Integrable g2 μ :=
      integrable_of_continuous_hasCompactSupport_vanishing hμ hg2_cont hg2_supp hg2_zero
    have hind_int : Integrable (fun x => {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x) μ := by
      have hmeas : AEStronglyMeasurable
          (fun x => {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x) μ :=
        (hg2_cont.measurable.indicator (measurableSet_le (by fun_prop) measurable_const)).aestronglyMeasurable
      refine Integrable.mono' hg2_int.norm hmeas (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} <;>
        simp [Set.indicator, hx]
    exact integral_add hg1_int hind_int
  have hJ_conv : Tendsto (fun n => ∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n) atTop
      (𝓝 (∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀)) := by
    have hsum := hJ_conv1.add hJ_conv2
    have hn : ∀ n, ∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n =
        ∫ x, g1 x ∂ν n + ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => g2 x) x ∂ν n :=
      fun n => hJ_eq (ν n) (hν n)
    have h0 := hJ_eq ν₀ hν₀
    simpa [hn, h0] using hsum
  -- finish by comparing with the cut-off integral
  have hJ_close : ∀ᶠ n in atTop,
      dist (∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n)
        (∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀) < ε / 2 :=
    hJ_conv.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hJ_close
  refine ⟨N, fun n hn => ?_⟩
  have hJn_close := hN n hn
  have hI_J_n := hI_J_bound (ν n) (C : ℝ) (hν n) (hR_tail_n n) (hC_n n)
  have hI_J_0 := hI_J_bound ν₀ C₀ hν₀ hR_tail_ν0 hC₀_le
  have hInJn_le : ‖(∫ x, levyRemainder h u x ∂ν n) -
      ∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n‖ ≤ ε / 4 := by
    calc
      _ ≤ ‖u‖ ^ 3 * δ * (C : ℝ) + ε / 8 := hI_J_n
      _ ≤ ε / 4 := by linarith [hδ_C]
  have hJ0I0_le : ‖(∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀) -
      (∫ x, levyRemainder h u x ∂ν₀)‖ ≤ ε / 4 := by
    have h0 : ‖(∫ x, levyRemainder h u x ∂ν₀) -
        ∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀‖ ≤ ε / 4 := by
      calc
        _ ≤ ‖u‖ ^ 3 * δ * C₀ + ε / 8 := hI_J_0
        _ ≤ ε / 4 := by linarith [hδ_C0]
    rwa [norm_sub_rev] at h0
  have htri : ‖(∫ x, levyRemainder h u x ∂ν n) - (∫ x, levyRemainder h u x ∂ν₀)‖ < ε := by
    have hsplit : (∫ x, levyRemainder h u x ∂ν n) - (∫ x, levyRemainder h u x ∂ν₀) =
        ((∫ x, levyRemainder h u x ∂ν n) - ∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n) +
        ((∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n) -
          (∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀)) +
        ((∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀) - (∫ x, levyRemainder h u x ∂ν₀)) := by ring
    rw [hsplit]
    set a : ℂ := (∫ x, levyRemainder h u x ∂ν n) - ∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n
    set b : ℂ := (∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν n) -
      (∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀)
    set c : ℂ := (∫ x, (χ x : ℂ) * levyRemainder h u x ∂ν₀) -
      (∫ x, levyRemainder h u x ∂ν₀)
    calc
      ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
      _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := by
        gcongr
        exact norm_add_le _ _
      _ = ‖a‖ + ‖b‖ + ‖c‖ := by ring
      _ < ε := by
        have ha : ‖a‖ ≤ ε / 4 := by simpa [a] using hInJn_le
        have hb : ‖b‖ < ε / 2 := by
          simpa [b, dist_eq_norm] using hJn_close
        have hc : ‖c‖ ≤ ε / 4 := by simpa [c] using hJ0I0_le
        linarith
  simpa [dist_eq_norm] using htri

/-- A convergent sequence of finite `ℝ≥0∞` values is bounded above by a finite `ℝ≥0`. -/
private lemma exists_nnreal_bound_of_tendsto_ennreal {a : ℕ → ℝ≥0∞} {a₀ : ℝ≥0∞}
    (hfin : ∀ n, a n ≠ ⊤) (hfin0 : a₀ ≠ ⊤) (h : Tendsto a atTop (𝓝 a₀)) :
    ∃ M : ℝ≥0, ∀ n, a n ≤ (M : ℝ≥0∞) := by
  have hstep : a₀ < a₀ + 1 := ENNReal.lt_add_right hfin0 one_ne_zero
  have hev : ∀ᶠ n in atTop, a n < a₀ + 1 := h.eventually (Iio_mem_nhds hstep)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hfin_initial : ∀ K : ℕ, ∃ M : ℝ≥0, ∀ n < K, a n ≤ (M : ℝ≥0∞) := by
    intro K
    induction K with
    | zero => exact ⟨0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ K ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max M (a K).toNNReal, fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
      · refine (hM n hlt).trans ?_
        rw [ENNReal.coe_max]
        exact le_max_left _ _
      · rw [heq, ENNReal.coe_max, ENNReal.coe_toNNReal (hfin K)]
        exact le_max_right _ _
  obtain ⟨M, hM⟩ := hfin_initial N
  have hM0top : a₀ + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin0, by simp⟩
  have hM0fin : a₀ + 1 ≠ ⊤ := hM0top.ne
  refine ⟨max M (a₀ + 1).toNNReal, fun n => ?_⟩
  by_cases hn : n < N
  · refine (hM n hn).trans ?_
    rw [ENNReal.coe_max]
    exact le_max_left _ _
  · have hnge : N ≤ n := Nat.le_of_not_lt hn
    have hle : a n ≤ ((a₀ + 1).toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal hM0fin]
      exact (hN n hnge).le
    refine hle.trans ?_
    rw [ENNReal.coe_max]
    exact le_max_right _ _

/-- A convergent real sequence is bounded above. -/
private lemma exists_bound_of_tendsto_real {a : ℕ → ℝ} {a₀ : ℝ}
    (h : Tendsto a atTop (𝓝 a₀)) : ∃ K : ℝ, ∀ n, a n ≤ K := by
  have hev : ∀ᶠ n in atTop, a n < a₀ + 1 := h.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hfin_n : ∀ K : ℕ, ∃ K' : ℝ, ∀ n < K, a n ≤ K' := by
    intro K
    induction K with
    | zero => exact ⟨0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ K ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨max L (a K), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact (hL n hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨K, hK⟩ := hfin_n N
  refine ⟨max K (a₀ + 1), fun n => ?_⟩
  by_cases hn : n < N
  · exact (hK n hn).trans (le_max_left _ _)
  · have hnge : N ≤ n := Nat.le_of_not_lt hn
    exact (hN n hnge).le.trans (le_max_right _ _)

/-- The trace of `truncCov` is the trace of `cov` plus the integral of `‖x‖²` over the ball. -/
private lemma trace_truncCov_eq (T : LevyTriple d) (h : ℝ) :
    ∑ i, T.truncCov h i i = (∑ i, T.cov i i) +
      ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => ‖x‖ ^ 2) x ∂T.levy := by
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h} with hA_def
  have hAmeas : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hInt_i : ∀ i : Fin d,
      Integrable (fun x => A.indicator (fun x => x i * x i) x) T.levy :=
    fun i => integrable_indicator_ball_coord_mul T.isLevyMeasure i i
  have hpoint_norm : (fun x => A.indicator (fun x => ‖x‖ ^ 2) x) =
      fun x => ∑ i, A.indicator (fun x => x i * x i) x := by
    funext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp only [Set.indicator_of_notMem hx, Finset.sum_const_zero]
  have hint_eq : ∫ x, A.indicator (fun x => ‖x‖ ^ 2) x ∂T.levy =
      ∑ i, ∫ x, A.indicator (fun x => x i * x i) x ∂T.levy := by
    rw [hpoint_norm]
    exact integral_finsetSum Finset.univ (fun i _ => hInt_i i)
  have hterm : ∀ i : Fin d,
      ∫ x, A.indicator (fun x => x i * x i) x ∂T.levy =
        T.truncCov h i i - T.cov i i := by
    intro i
    rw [integral_indicator hAmeas]
    unfold LevyTriple.truncCov
    ring
  rw [hint_eq]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  ring

/-- The integral of `‖x‖² ∧ 1` over the ball of radius `h` is bounded by the trace of
`truncCov h`. -/
private lemma lintegral_ball_min_le_trace (T : LevyTriple d) (h : ℝ) :
    ∫⁻ x, {x | ‖x‖ ≤ h}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x ∂T.levy ≤
      ENNReal.ofReal (∑ i, T.truncCov h i i) := by
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h} with hA_def
  have hAmeas : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hInt_i : ∀ i : Fin d,
      Integrable (fun x => A.indicator (fun x => x i * x i) x) T.levy :=
    fun i => integrable_indicator_ball_coord_mul T.isLevyMeasure i i
  have hpoint_norm : (fun x => A.indicator (fun x => ‖x‖ ^ 2) x) =
      fun x => ∑ i, A.indicator (fun x => x i * x i) x := by
    funext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp only [Set.indicator_of_notMem hx, Finset.sum_const_zero]
  have hInt_norm : Integrable (fun x => A.indicator (fun x => ‖x‖ ^ 2) x) T.levy := by
    rw [hpoint_norm]
    exact integrable_finsetSum Finset.univ (fun i _ => hInt_i i)
  have hInt_norm_nonneg : ∀ x, 0 ≤ A.indicator (fun x => ‖x‖ ^ 2) x := by
    intro x
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  have hnorm_eq : ∫ x, A.indicator (fun x => ‖x‖ ^ 2) x ∂T.levy =
      (∑ i, T.truncCov h i i) - (∑ i, T.cov i i) := by
    have h1 : ∫ x, A.indicator (fun x => ‖x‖ ^ 2) x ∂T.levy =
        ∑ i, ∫ x, A.indicator (fun x => x i * x i) x ∂T.levy := by
      rw [hpoint_norm]
      exact integral_finsetSum Finset.univ (fun i _ => hInt_i i)
    have hterm : ∀ i : Fin d,
        ∫ x, A.indicator (fun x => x i * x i) x ∂T.levy =
          T.truncCov h i i - T.cov i i := by
      intro i
      rw [integral_indicator hAmeas]
      unfold LevyTriple.truncCov
      ring
    rw [h1]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
  have hcov_nonneg : 0 ≤ ∑ i, T.cov i i :=
    Finset.sum_nonneg fun i _ => T.posSemidef.diag_nonneg
  calc
    ∫⁻ x, {x | ‖x‖ ≤ h}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x ∂T.levy
        ≤ ∫⁻ x, {x | ‖x‖ ≤ h}.indicator (fun x => ‖x‖ₑ ^ 2) x ∂T.levy := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
            exact min_le_left _ _
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    _ = ∫⁻ x, ENNReal.ofReal ({x | ‖x‖ ≤ h}.indicator (fun x => ‖x‖ ^ 2) x) ∂T.levy := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, enorm_eq_ofReal_norm,
              ← ENNReal.ofReal_pow (norm_nonneg x)]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
            simp
    _ = ENNReal.ofReal (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => ‖x‖ ^ 2) x ∂T.levy) := by
          rw [ofReal_integral_eq_lintegral_ofReal hInt_norm (ae_of_all _ hInt_norm_nonneg)]
    _ ≤ ENNReal.ofReal (∑ i, T.truncCov h i i) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hnorm_eq]
          linarith

/-- [kallenberg2021], Theorem 7.7: convergence of the truncated covariance matrices and of the
punctured Lévy measures yields a uniform bound on the second-moment lintegrals. -/
theorem exists_lintegral_min_le_of_tendsto {T : ℕ → LevyTriple d}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} (hν₀ : ν₀.IsLevyMeasure)
    {h : ℝ} (hh : 0 < h) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 A))
    (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop ν₀) :
    ∃ C : ℝ≥0, ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂(T n).levy ≤ C := by
  have hA_entry : ∀ i j : Fin d,
      Tendsto (fun n => (T n).truncCov h i j) atTop (𝓝 (A i j)) := by
    intro i j
    have hcont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hcont.tendsto A).comp hA
  have htrace_conv : Tendsto (fun n => ∑ i, (T n).truncCov h i i) atTop
      (𝓝 (∑ i, A i i)) := by
    exact tendsto_finsetSum Finset.univ (fun i _ => hA_entry i i)
  obtain ⟨Kreal, hK⟩ := exists_bound_of_tendsto_real htrace_conv
  set Knn : ℝ≥0 := ⟨max Kreal 0, le_max_right _ _⟩ with hKnn_def
  have htrace_le_Knn : ∀ n, (∑ i, (T n).truncCov h i i) ≤ (Knn : ℝ) := by
    intro n
    exact (hK n).trans (le_max_left _ _)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max 0 (min 1 ((2 * ‖x‖ - h) / h))
  have hf_cont : Continuous f := by fun_prop
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf_le_one : ∀ x, f x ≤ 1 := fun x => max_le (by norm_num) (min_le_left _ _)
  have hf_zero_low : ∀ x, ‖x‖ ≤ h / 2 → f x = 0 := by
    intro x hx
    have hnum : 2 * ‖x‖ - h ≤ 0 := by linarith
    have hdiv : (2 * ‖x‖ - h) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hh.le
    have hmin : min 1 ((2 * ‖x‖ - h) / h) = (2 * ‖x‖ - h) / h :=
      min_eq_right (hdiv.trans zero_le_one)
    rw [show f x = max 0 ((2 * ‖x‖ - h) / h) by simp [f, hmin], max_eq_left hdiv]
  have hf_one_high : ∀ x, h ≤ ‖x‖ → f x = 1 := by
    intro x hx
    have hge : (1 : ℝ) ≤ (2 * ‖x‖ - h) / h := by
      rw [le_div_iff₀ hh]
      linarith
    have hmin : min 1 ((2 * ‖x‖ - h) / h) = 1 := min_eq_left hge
    simp [f, hmin]
  have hf_zero_near0 : ∀ᶠ x in 𝓝 0, f x = 0 := by
    refine Metric.eventually_nhds_iff.mpr ⟨h / 2, by positivity, fun x hx => ?_⟩
    have hxlt : ‖x‖ < h / 2 := by simpa using hx
    exact hf_zero_low x hxlt.le
  have hf_cocomp : Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    have hmem : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin d)), h < ‖x‖ := by
      refine Filter.eventually_of_mem
        (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) h).compl_mem_cocompact
        fun x hx => ?_
      have hnot : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) h := hx
      simpa [Metric.mem_closedBall] using hnot
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hmem] with x hx
    exact (hf_one_high x hx.le).symm
  have htest : IsPuncturedTest f :=
    ⟨hf_cont, hf_nonneg, hf_zero_near0, ⟨1, hf_cocomp⟩⟩
  have hconv_f := hv f htest
  have hmeas_gt : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | h / 2 < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have ha_le_measure : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))),
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ μ {x | h / 2 < ‖x‖} := by
    intro μ
    calc
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ
          ≤ ∫⁻ x, {x | h / 2 < ‖x‖}.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | h / 2 < ‖x‖}
            · rw [Set.indicator_of_mem hx]
              exact ENNReal.ofReal_le_one.mpr (hf_le_one x)
            · rw [Set.indicator_of_notMem hx]
              have hxlow : ‖x‖ ≤ h / 2 := le_of_not_gt hx
              rw [hf_zero_low x hxlow]
              simp
      _ = μ {x | h / 2 < ‖x‖} := by
            simpa using (MeasureTheory.lintegral_indicator_const (μ := μ) hmeas_gt (1 : ℝ≥0∞))
  have hgt_fin : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ.IsLevyMeasure →
      μ {x | h / 2 < ‖x‖} ≠ ⊤ := by
    intro μ hμ
    have hsub : {x : EuclideanSpace ℝ (Fin d) | h / 2 < ‖x‖} ⊆ {x | h / 2 ≤ ‖x‖} :=
      fun x hx => le_of_lt (show h / 2 < ‖x‖ from hx)
    exact (lt_of_le_of_lt (measure_mono hsub) (measure_norm_ge_lt_top hμ (by linarith))).ne
  have ha_fin : ∀ n, (∫⁻ x, ENNReal.ofReal (f x) ∂(T n).levy) ≠ ⊤ := by
    intro n
    exact (lt_of_le_of_lt (ha_le_measure (T n).levy)
      (lt_top_iff_ne_top.mpr (hgt_fin (T n).levy (T n).isLevyMeasure))).ne
  have hlim_fin : (∫⁻ x, ENNReal.ofReal (f x) ∂ν₀) ≠ ⊤ :=
    (lt_of_le_of_lt (ha_le_measure ν₀) (lt_top_iff_ne_top.mpr (hgt_fin ν₀ hν₀))).ne
  obtain ⟨Mout, hMout⟩ := exists_nnreal_bound_of_tendsto_ennreal ha_fin hlim_fin hconv_f
  have hout_le : ∀ n, ∫⁻ x, {x | h < ‖x‖}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x
      ∂(T n).levy ≤ (Mout : ℝ≥0∞) := by
    intro n
    calc
      ∫⁻ x, {x | h < ‖x‖}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x ∂(T n).levy
          ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂(T n).levy := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖}
            · rw [Set.indicator_of_mem hx]
              have hfx : f x = 1 := hf_one_high x hx.le
              rw [hfx, ENNReal.ofReal_one]
              exact min_le_right _ _
            · rw [Set.indicator_of_notMem hx]
              positivity
      _ ≤ (Mout : ℝ≥0∞) := hMout n
  have hsplit : ∀ n, ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂(T n).levy =
      (∫⁻ x, {x | ‖x‖ ≤ h}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x ∂(T n).levy) +
      (∫⁻ x, {x | h < ‖x‖}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x ∂(T n).levy) := by
    intro n
    have hmeas_min : Measurable (fun x : EuclideanSpace ℝ (Fin d) => min (‖x‖ₑ ^ 2) 1) := by
      measurability
    have hmeas_ind : Measurable (fun x : EuclideanSpace ℝ (Fin d) =>
        {x | ‖x‖ ≤ h}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x) :=
      hmeas_min.indicator (measurableSet_le continuous_norm.measurable measurable_const)
    rw [← lintegral_add_left hmeas_ind]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}
    · have hx' : x ∉ {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖} := by
        simp only [Set.mem_ofPred_eq, not_lt]
        exact hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hx']
      simp
    · have hx' : x ∈ {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖} := by
        simp only [Set.mem_ofPred_eq]
        exact not_le.mp hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx']
      simp
  refine ⟨Knn + Mout, fun n => ?_⟩
  rw [hsplit n]
  calc
    (∫⁻ x, {x | ‖x‖ ≤ h}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x ∂(T n).levy) +
        (∫⁻ x, {x | h < ‖x‖}.indicator (fun x => min (‖x‖ₑ ^ 2) 1) x ∂(T n).levy)
        ≤ ENNReal.ofReal (∑ i, (T n).truncCov h i i) + (Mout : ℝ≥0∞) :=
          add_le_add (lintegral_ball_min_le_trace (T n) h) (hout_le n)
    _ ≤ (Knn : ℝ≥0∞) + (Mout : ℝ≥0∞) := by
          gcongr
          simpa using ENNReal.ofReal_le_ofReal (htrace_le_Knn n)
    _ = ((Knn + Mout : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_add]

/-- Symmetry of the truncated covariance matrix. -/
private lemma truncCov_symm (T : LevyTriple d) (h : ℝ) (i j : Fin d) :
    T.truncCov h i j = T.truncCov h j i := by
  unfold LevyTriple.truncCov
  have hcov : T.cov i j = T.cov j i := by
    have h1 := T.posSemidef.1.apply i j
    simpa using h1.symm
  have hint : (∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x i * x j ∂T.levy) =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h}, x j * x i ∂T.levy := by
    congr 1
    funext x
    ring
  rw [hcov, hint]

/-- The matrix quadratic form as a double sum. -/
private lemma dotProduct_mulVec_eq_sum (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ M.mulVec v = ∑ i, ∑ j, v i * M i j * v j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The quadratic form of the ball integral matrix is the ball integral of the squared linear
form. -/
private lemma quad_form_ball_integral_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {h : ℝ} (v : Fin d → ℝ) :
    ∑ i, ∑ j, v i * (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x ∂ν) * v j =
      ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (∑ i, v i * x i) ^ 2) x ∂ν := by
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h} with hA_def
  have hAmeas : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hint_coord : ∀ i j : Fin d, Integrable (fun x => A.indicator (fun x => x i * x j) x) ν :=
    fun i j => integrable_indicator_ball_coord_mul hν i j
  have hint_term : ∀ i j : Fin d,
      Integrable (fun x => A.indicator (fun x => v i * x i * x j * v j) x) ν := by
    intro i j
    have h := (hint_coord i j).const_mul (v i * v j)
    refine h.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx, mul_assoc, mul_left_comm, mul_comm]
  have hterm : ∀ i j : Fin d,
      v i * (∫ x, A.indicator (fun x => x i * x j) x ∂ν) * v j =
        ∫ x, A.indicator (fun x => v i * x i * x j * v j) x ∂ν := by
    intro i j
    have hfun : (fun x => A.indicator (fun x => v i * x i * x j * v j) x) =
        fun x => v i * (A.indicator (fun x => x i * x j) x * v j) := by
      funext x
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx, mul_assoc, mul_left_comm, mul_comm]
    rw [hfun, integral_const_mul, integral_mul_const]
    ring
  have hsum_int : ∫ x, (∑ i : Fin d, ∑ j : Fin d,
        A.indicator (fun x => v i * x i * x j * v j) x) ∂ν =
      ∑ i : Fin d, ∫ x, (∑ j : Fin d,
        A.indicator (fun x => v i * x i * x j * v j) x) ∂ν := by
    have hInt_i : ∀ i : Fin d, Integrable (fun x => ∑ j : Fin d,
        A.indicator (fun x => v i * x i * x j * v j) x) ν := by
      intro i
      simpa using (integrable_finsetSum Finset.univ (fun j _ => hint_term i j))
    simpa using (integral_finsetSum Finset.univ (fun i _ => hInt_i i))
  have hsum_j : ∀ i : Fin d, ∫ x, (∑ j : Fin d,
        A.indicator (fun x => v i * x i * x j * v j) x) ∂ν =
      ∑ j : Fin d, ∫ x, A.indicator (fun x => v i * x i * x j * v j) x ∂ν := by
    intro i
    simpa using (integral_finsetSum Finset.univ (fun j _ => hint_term i j))
  have hpoint : (fun x => ∑ i : Fin d, ∑ j : Fin d,
        A.indicator (fun x => v i * x i * x j * v j) x) =
      A.indicator (fun x => (∑ i, v i * x i) ^ 2) := by
    funext x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp [Set.indicator_of_notMem hx]
  calc
    ∑ i, ∑ j, v i * (∫ x, A.indicator (fun x => x i * x j) x ∂ν) * v j
        = ∑ i, ∑ j, ∫ x, A.indicator (fun x => v i * x i * x j * v j) x ∂ν := by
          simp_rw [hterm]
    _ = ∑ i, ∫ x, ∑ j, A.indicator (fun x => v i * x i * x j * v j) x ∂ν := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (hsum_j i).symm
    _ = ∫ x, ∑ i, ∑ j, A.indicator (fun x => v i * x i * x j * v j) x ∂ν := hsum_int.symm
    _ = ∫ x, A.indicator (fun x => (∑ i, v i * x i) ^ 2) x ∂ν := by rw [hpoint]

/-- For any `η > 0`, eventually the integral of `⟨u, x⟩²` over the ball of radius `h` is larger
than its limit minus `η`. -/
private lemma eventually_integral_ball_inner_sq_gt
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} {ν₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ∀ n, (ν n).IsLevyMeasure) (hν₀ : ν₀.IsLevyMeasure)
    (hv : TendstoPunctured ν atTop ν₀) {h : ℝ} (hh : 0 < h)
    (hsphere : ν₀ {x | ‖x‖ = h} = 0) (u : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    ∃ N, ∀ n ≥ N,
      (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀) - η <
        ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν n := by
  let ε : ℕ → ℝ := fun k => (h / 2) * (1 / ((k : ℝ) + 1))
  have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
  have hε_le_half : ∀ k, ε k ≤ h / 2 := by
    intro k
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ h / 2)
    simpa [ε] using this
  have hε_tr : Tendsto ε atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := h / 2)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hfun : (fun k : ℕ => (h / 2) * (1 / ((k : ℝ) + 1))) = ε := by
      funext k; rfl
    rw [hfun] at h1
    simpa using h1
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun k x =>
    max 0 (min 1 ((‖x‖ - ε k) / ε k)) * max 0 (min 1 ((h - ‖x‖) / ε k))
  have hg_cont : ∀ k, Continuous (g k) := by
    intro k
    dsimp [g]
    fun_prop
  have hg_nonneg : ∀ k x, 0 ≤ g k x := by
    intro k x
    exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hg_le_one : ∀ k x, g k x ≤ 1 := by
    intro k x
    have h1 : max 0 (min 1 ((‖x‖ - ε k) / ε k)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have h2 : max 0 (min 1 ((h - ‖x‖) / ε k)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    have h2n : 0 ≤ max 0 (min 1 ((h - ‖x‖) / ε k)) := le_max_left _ _
    dsimp [g]
    calc
      max 0 (min 1 ((‖x‖ - ε k) / ε k)) * max 0 (min 1 ((h - ‖x‖) / ε k))
          ≤ 1 * 1 := mul_le_mul h1 h2 h2n zero_le_one
      _ = 1 := one_mul 1
  have hg_zero_low : ∀ k x, ‖x‖ ≤ ε k → g k x = 0 := by
    intro k x hx
    have hnum : ‖x‖ - ε k ≤ 0 := by linarith
    have hdiv : (‖x‖ - ε k) / ε k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (hε_pos k).le
    have hmin : min 1 ((‖x‖ - ε k) / ε k) = (‖x‖ - ε k) / ε k :=
      min_eq_right (hdiv.trans zero_le_one)
    have h1 : max 0 (min 1 ((‖x‖ - ε k) / ε k)) = 0 := by
      rw [hmin, max_eq_left hdiv]
    simp [g, h1]
  have hg_zero_high : ∀ k x, h ≤ ‖x‖ → g k x = 0 := by
    intro k x hx
    have hnum : h - ‖x‖ ≤ 0 := by linarith
    have hdiv : (h - ‖x‖) / ε k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum (hε_pos k).le
    have hmin : min 1 ((h - ‖x‖) / ε k) = (h - ‖x‖) / ε k :=
      min_eq_right (hdiv.trans zero_le_one)
    have h2 : max 0 (min 1 ((h - ‖x‖) / ε k)) = 0 := by
      rw [hmin, max_eq_left hdiv]
    simp [g, h2]
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ h} with hA_def
  set B : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 < ‖x‖ ∧ ‖x‖ < h} with hB_def
  have hA_meas : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hF_cont : ∀ k, Continuous (fun x : EuclideanSpace ℝ (Fin d) => g k x * (⟪u, x⟫ : ℝ) ^ 2) := by
    intro k
    exact (hg_cont k).mul (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => (⟪u, x⟫ : ℝ) ^ 2)
  have hF_supp : ∀ k, HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) => g k x * (⟪u, x⟫ : ℝ) ^ 2) := by
    intro k
    have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin d) => g k x * (⟪u, x⟫ : ℝ) ^ 2) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) h := by
      intro x hx
      simp only [Function.mem_support] at hx
      have hlt : ‖x‖ < h := by
        by_contra hle
        exact hx (by rw [hg_zero_high k x (not_lt.mp hle), zero_mul])
      simpa [Metric.mem_closedBall] using hlt.le
    exact IsCompact.of_isClosed_subset
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) h)
      (isClosed_tsupport _) (closure_minimal hsub Metric.isClosed_closedBall)
  have hF_zero : ∀ k, ∀ᶠ x in 𝓝 0, g k x * (⟪u, x⟫ : ℝ) ^ 2 = 0 := by
    intro k
    refine Metric.eventually_nhds_iff.mpr ⟨ε k, hε_pos k, fun x hx => ?_⟩
    have hxlt : ‖x‖ < ε k := by simpa using hx
    rw [hg_zero_low k x hxlt.le, zero_mul]
  have hF_conv_n : ∀ k, Tendsto (fun n => ∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν n) atTop
      (𝓝 (∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν₀)) := by
    intro k
    exact tendsto_integral_continuous_compact_vanishing_real hν hν₀ hv
      (hF_cont k) (hF_supp k) (hF_zero k)
  have hF_le_A : ∀ k x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ≤
      A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x := by
    intro k x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hsq_nonneg : 0 ≤ (⟪u, x⟫ : ℝ) ^ 2 := sq_nonneg _
      calc
        g k x * (⟪u, x⟫ : ℝ) ^ 2 ≤ 1 * (⟪u, x⟫ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (hg_le_one k x) hsq_nonneg
        _ = (⟪u, x⟫ : ℝ) ^ 2 := one_mul _
    · rw [Set.indicator_of_notMem hx]
      have hxh : h < ‖x‖ := by simpa [A] using not_le.mp hx
      rw [hg_zero_high k x hxh.le, zero_mul]
  -- dominated convergence of the approximating integrals against ν₀
  have hbound_int : Integrable (A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2)) ν₀ := by
    simpa [A] using integrable_indicator_ball_inner_sq hν₀ (h := h) u
  have hpoint_lim : ∀ᵐ x ∂ν₀, Tendsto (fun k => g k x * (⟪u, x⟫ : ℝ) ^ 2) atTop
      (𝓝 (B.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x)) := by
    refine ae_of_all _ fun x => ?_
    have hg_lim : Tendsto (fun k => g k x) atTop (𝓝 (B.indicator (fun _ => (1 : ℝ)) x)) := by
      by_cases hxB : x ∈ B
      · have hxpos : 0 < ‖x‖ := hxB.1
        have hxlt : ‖x‖ < h := hxB.2
        have hev : ∀ᶠ k in atTop, ε k < min (‖x‖ / 2) (h - ‖x‖) :=
          hε_tr.eventually (Iio_mem_nhds (lt_min (by linarith) (by linarith)))
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [hev] with k hk
        have hk1 : ε k < ‖x‖ / 2 := hk.trans_le (min_le_left _ _)
        have hk2 : ε k < h - ‖x‖ := hk.trans_le (min_le_right _ _)
        have h1 : max 0 (min 1 ((‖x‖ - ε k) / ε k)) = 1 := by
          have hge : (1 : ℝ) ≤ (‖x‖ - ε k) / ε k := by
            rw [le_div_iff₀ (hε_pos k)]; linarith
          rw [min_eq_left hge]; simp
        have h2 : max 0 (min 1 ((h - ‖x‖) / ε k)) = 1 := by
          have hge : (1 : ℝ) ≤ (h - ‖x‖) / ε k := by
            rw [le_div_iff₀ (hε_pos k)]; linarith
          rw [min_eq_left hge]; simp
        rw [show g k x = 1 from by simp [g, h1, h2], Set.indicator_of_mem hxB]
      · have hg_zero : ∀ k, g k x = 0 := by
          intro k
          by_cases hx0 : ‖x‖ = 0
          · apply hg_zero_low k x
            rw [hx0]
            exact (hε_pos k).le
          · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
            have hxh : h ≤ ‖x‖ := by
              by_contra hlt
              exact hxB ⟨hxpos, lt_of_not_ge hlt⟩
            exact hg_zero_high k x hxh
        have hconst : (fun k => g k x) = fun _ => 0 := funext hg_zero
        rw [hconst, Set.indicator_of_notMem hxB]
        exact tendsto_const_nhds
    have h := hg_lim.mul_const ((⟪u, x⟫ : ℝ) ^ 2)
    by_cases hxB : x ∈ B
    · simpa [Set.indicator_of_mem hxB] using h
    · simpa [Set.indicator_of_notMem hxB] using h
  have hF_conv_0 : Tendsto (fun k => ∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν₀) atTop
      (𝓝 (∫ x, B.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x)
      (fun k => (hF_cont k).aestronglyMeasurable)
      hbound_int
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nonneg k x) (sq_nonneg _))]
        exact hF_le_A k x)
      hpoint_lim
  -- identify the integral on `B` with the integral on `A` using the sphere null set
  have hBA_int : (∫ x, B.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀) =
      ∫ x, A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀ := by
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂ν₀, ‖x‖ ≠ h := by
      rw [ae_iff]
      simpa using hsphere
    filter_upwards [hae] with x hx
    by_cases hx0 : ‖x‖ = 0
    · have hxzero : x = 0 := norm_eq_zero.mp hx0
      have hA_mem : x ∈ A := by simp [A, hxzero, hh.le]
      have hB_not : x ∉ B := by simp [B, hxzero]
      rw [Set.indicator_of_mem hA_mem (fun x => (⟪u, x⟫ : ℝ) ^ 2),
        Set.indicator_of_notMem hB_not (fun x => (⟪u, x⟫ : ℝ) ^ 2)]
      simp [hxzero]
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      by_cases hlt : ‖x‖ < h
      · have hA_mem : x ∈ A := by simpa [A] using hlt.le
        have hB_mem : x ∈ B := ⟨hxpos, hlt⟩
        rw [Set.indicator_of_mem hA_mem (fun x => (⟪u, x⟫ : ℝ) ^ 2),
          Set.indicator_of_mem hB_mem (fun x => (⟪u, x⟫ : ℝ) ^ 2)]
      · have hgt : h < ‖x‖ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)
        have hA_not : x ∉ A := by
          simp only [A, Set.mem_ofPred_eq, not_le]
          exact hgt
        have hB_not : x ∉ B := fun hc => hlt hc.2
        rw [Set.indicator_of_notMem hA_not (fun x => (⟪u, x⟫ : ℝ) ^ 2),
          Set.indicator_of_notMem hB_not (fun x => (⟪u, x⟫ : ℝ) ^ 2)]
  have hF_conv_0' : Tendsto (fun k => ∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν₀) atTop
      (𝓝 (∫ x, A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀)) := by
    rw [hBA_int] at hF_conv_0
    exact hF_conv_0
  -- extract `k` and then `N`
  have hev_k : ∀ᶠ k in atTop,
      (∫ x, A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀) - η / 2 <
        ∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν₀ := by
    refine hF_conv_0'.eventually ?_
    have hpos : 0 < η / 2 := by positivity
    have hmem : Set.Ioi ((∫ x, A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀) - η / 2) ∈
        𝓝 (∫ x, A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀) :=
      Ioi_mem_nhds (by linarith)
    exact hmem
  obtain ⟨k, hk⟩ := hev_k.exists
  have hconv_k := hF_conv_n k
  have hev_n : ∀ᶠ n in atTop,
      (∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν₀) - η / 2 <
        ∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν n := by
    refine hconv_k.eventually ?_
    exact Ioi_mem_nhds (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_n
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hk
  have h2 := hN n hn
  have hmono : ∫ x, g k x * (⟪u, x⟫ : ℝ) ^ 2 ∂ν n ≤
      ∫ x, A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν n := by
    have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => g k x * (⟪u, x⟫ : ℝ) ^ 2) (ν n) :=
      integrable_of_continuous_hasCompactSupport_vanishing (hν n) (hF_cont k) (hF_supp k) (hF_zero k)
    have hA_int : Integrable (A.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2)) (ν n) := by
      simpa [A] using integrable_indicator_ball_inner_sq (hν n) (h := h) u
    exact integral_mono hg_int hA_int (fun x => hF_le_A k x)
  linarith

/-- [kallenberg2021], Theorem 7.7: convergent truncated covariances and drifts, together with
punctured vague convergence of the Lévy measures, give a limiting characteristic triple. -/
theorem exists_levyTriple_of_tendsto_trunc {T : ℕ → LevyTriple d}
    {ν₀ : Measure (EuclideanSpace ℝ (Fin d))} (hν₀ : ν₀.IsLevyMeasure) {h : ℝ} (hh : 0 < h)
    (hsphere : ν₀ {x | ‖x‖ = h} = 0) {A : Matrix (Fin d) (Fin d) ℝ} {B : EuclideanSpace ℝ (Fin d)}
    (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 B))
    (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop ν₀) :
    ∃ T₀ : LevyTriple d, T₀.levy = ν₀ ∧ T₀.truncCov h = A ∧ T₀.truncDrift h = B := by
  have _ : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 B) := hB
  set E : Matrix (Fin d) (Fin d) ℝ :=
    fun i j => ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x ∂ν₀ with hE_def
  set cov₀ : Matrix (Fin d) (Fin d) ℝ := A - E with hcov₀_def
  set drift₀ : EuclideanSpace ℝ (Fin d) :=
    B + (∫ x in {x | h < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν₀) -
      (∫ x in {x | 1 < ‖x‖ ∧ ‖x‖ ≤ h}, x ∂ν₀) with hdrift₀_def
  have hA_entry : ∀ i j : Fin d,
      Tendsto (fun n => (T n).truncCov h i j) atTop (𝓝 (A i j)) := by
    intro i j
    have hcont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hcont.tendsto A).comp hA
  have hA_symm : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change A j i = A i j
    have h1 : Tendsto (fun n => (T n).truncCov h j i) atTop (𝓝 (A j i)) := hA_entry j i
    have h2 : Tendsto (fun n => (T n).truncCov h j i) atTop (𝓝 (A i j)) := by
      have heq : (fun n => (T n).truncCov h j i) = fun n => (T n).truncCov h i j := by
        funext n
        exact truncCov_symm (T n) h j i
      rw [heq]
      exact hA_entry i j
    exact tendsto_nhds_unique h1 h2
  have hE_symm : E.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change E j i = E i j
    simp only [hE_def]
    congr 1
    funext x
    by_cases hx : ‖x‖ ≤ h <;> simp [Set.indicator, hx, mul_comm]
  have hcov₀_herm : cov₀.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change cov₀ j i = cov₀ i j
    have hAij : A j i = A i j := by
      have := hA_symm.apply i j
      simpa using this
    have hEij : E j i = E i j := by
      have := hE_symm.apply i j
      simpa using this
    simp only [hcov₀_def, Matrix.sub_apply, hAij, hEij]
  have hcov₀_psd : cov₀.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hcov₀_herm, fun v => ?_⟩
    have hstar : star v = v := by
      ext i
      simp
    rw [hstar]
    by_contra hneg
    have hvneg : v ⬝ᵥ cov₀.mulVec v < 0 := lt_of_not_ge hneg
    set gap : ℝ := -(v ⬝ᵥ cov₀.mulVec v) with hgap_def
    have hgap_pos : 0 < gap := by rw [hgap_def]; linarith
    set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v with hu_def
    have hu_apply : ∀ i, u i = v i := fun i => by simp [u]
    have hquad_A_n : ∀ n, v ⬝ᵥ ((T n).truncCov h).mulVec v =
        v ⬝ᵥ ((T n).cov.mulVec v) +
          ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂(T n).levy := by
      intro n
      rw [dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum]
      have hq := truncCov_quad_eq (h := h) (T n) u
      simpa [hu_apply] using hq
    have hcov0_eq : v ⬝ᵥ cov₀.mulVec v =
        v ⬝ᵥ A.mulVec v - v ⬝ᵥ E.mulVec v := by
      rw [dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum]
      simp_rw [hcov₀_def, Matrix.sub_apply]
      have hpoint : ∀ i j : Fin d,
          v i * (A i j - E i j) * v j = v i * A i j * v j - v i * E i j * v j := by
        intro i j; ring
      simp_rw [hpoint, Finset.sum_sub_distrib]
    have hE_quad : v ⬝ᵥ E.mulVec v =
        ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀ := by
      rw [dotProduct_mulVec_eq_sum]
      have hq := quad_form_ball_integral_eq (ν := ν₀) hν₀ (h := h) v
      have hinner : (fun x : EuclideanSpace ℝ (Fin d) => (∑ i, v i * x i) ^ 2) =
          fun x => (⟪u, x⟫ : ℝ) ^ 2 := by
        funext x
        rw [inner_eq_sum]
      simpa [hE_def, hinner] using hq
    set I0 : ℝ := ∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂ν₀
      with hI0_def
    have hquad_A : v ⬝ᵥ A.mulVec v = v ⬝ᵥ cov₀.mulVec v + I0 := by
      rw [hcov0_eq, hE_quad, hI0_def]
      ring
    have hquad_conv : Tendsto (fun n => v ⬝ᵥ ((T n).truncCov h).mulVec v) atTop
        (𝓝 (v ⬝ᵥ A.mulVec v)) := by
      have hcont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => v ⬝ᵥ M.mulVec v := by
        simp only [dotProduct_mulVec_eq_sum]
        fun_prop
      simpa [Function.comp_def] using (hcont.tendsto A).comp hA
    have hI_le_An : ∀ n,
        (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂(T n).levy) ≤
          v ⬝ᵥ ((T n).truncCov h).mulVec v := by
      intro n
      rw [hquad_A_n n]
      have hcov_nn : 0 ≤ v ⬝ᵥ ((T n).cov.mulVec v) := by
        have := (T n).posSemidef.dotProduct_mulVec_nonneg v
        simpa [hstar] using this
      linarith
    have hevA : ∀ᶠ n in atTop,
        v ⬝ᵥ ((T n).truncCov h).mulVec v < v ⬝ᵥ A.mulVec v + gap / 2 :=
      hquad_conv.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨N1, hN1⟩ := eventually_integral_ball_inner_sq_gt
      (fun n => (T n).isLevyMeasure) hν₀ hv hh hsphere u (η := gap / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hevA
    set n := max N1 N2
    have hI_gt : I0 - gap / 2 <
        (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => (⟪u, x⟫ : ℝ) ^ 2) x ∂(T n).levy) := by
      have := hN1 n (le_max_left _ _)
      simpa [I0] using this
    have hAn_lt : v ⬝ᵥ ((T n).truncCov h).mulVec v < v ⬝ᵥ A.mulVec v + gap / 2 :=
      hN2 n (le_max_right _ _)
    have hAval : v ⬝ᵥ A.mulVec v = I0 - gap := by
      have hc : v ⬝ᵥ cov₀.mulVec v = -gap := by rw [hgap_def]; ring
      rw [hquad_A, hc]
      ring
    have hle := hI_le_An n
    linarith
  let T₀ : LevyTriple d := ⟨cov₀, drift₀, ν₀, hcov₀_psd, hν₀⟩
  refine ⟨T₀, rfl, ?_, ?_⟩
  · ext i j
    have hAmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ h} :=
      measurableSet_le continuous_norm.measurable measurable_const
    simp only [T₀, hcov₀_def, hE_def, LevyTriple.truncCov]
    rw [← integral_indicator (f := fun x => x i * x j) hAmeas]
    change A i j - (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x ∂ν₀) +
      (∫ x, {x | ‖x‖ ≤ h}.indicator (fun x => x i * x j) x ∂ν₀) = A i j
    ring
  · have hsetC_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | h < ‖x‖ ∧ ‖x‖ ≤ 1} :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hsetB_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ h} :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    simp only [T₀, hdrift₀_def, LevyTriple.truncDrift]
    abel

/-- [kallenberg2021], Theorem 7.7: convergence of the truncated covariances, truncated drifts and
punctured Lévy measures implies convergence of the Lévy–Khinchin exponents. -/
theorem tendsto_levyExponent_of_tendsto_trunc {T : ℕ → LevyTriple d} {T₀ : LevyTriple d} {h : ℝ}
    (hh : 0 < h) (hsphere : T₀.levy {x | ‖x‖ = h} = 0)
    (hA : Tendsto (fun n ↦ (T n).truncCov h) atTop (𝓝 (T₀.truncCov h)))
    (hB : Tendsto (fun n ↦ (T n).truncDrift h) atTop (𝓝 (T₀.truncDrift h)))
    (hv : TendstoPunctured (fun n ↦ (T n).levy) atTop T₀.levy)
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ levyExponent (T n) u) atTop (𝓝 (levyExponent T₀ u)) := by
  have hinner_cont : Continuous fun v : EuclideanSpace ℝ (Fin d) => ⟪u, v⟫ := by fun_prop
  have hdrift_conv : Tendsto (fun n => ⟪u, (T n).truncDrift h⟫) atTop
      (𝓝 ⟪u, T₀.truncDrift h⟫) :=
    (hinner_cont.tendsto _).comp hB
  have hdrift_term : Tendsto (fun n => (⟪u, (T n).truncDrift h⟫ : ℂ) * I) atTop
      (𝓝 ((⟪u, T₀.truncDrift h⟫ : ℂ) * I)) := by
    have hcast := (Complex.continuous_ofReal.tendsto (⟪u, T₀.truncDrift h⟫)).comp hdrift_conv
    have hmul := hcast.mul (tendsto_const_nhds (x := I))
    simpa using hmul
  have hquad_cont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ =>
      (∑ i, ∑ j, u i * M i j * u j : ℝ) := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    have hij : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact (continuous_const.mul hij).mul continuous_const
  have hquad_real : Tendsto (fun n =>
      (∑ i, ∑ j, u i * (T n).truncCov h i j * u j : ℝ)) atTop
      (𝓝 (∑ i, ∑ j, u i * T₀.truncCov h i j * u j : ℝ)) :=
    (hquad_cont.tendsto _).comp hA
  have hquad_term : Tendsto (fun n =>
      ((∑ i, ∑ j, u i * (T n).truncCov h i j * u j : ℝ) : ℂ) / 2) atTop
      (𝓝 (((∑ i, ∑ j, u i * T₀.truncCov h i j * u j : ℝ) : ℂ) / 2)) := by
    have hcast := (Complex.continuous_ofReal.tendsto _).comp hquad_real
    have hmul := hcast.mul_const (1 / 2 : ℂ)
    simpa [div_eq_mul_inv] using hmul
  have hC_exists := exists_lintegral_min_le_of_tendsto (T := T) T₀.isLevyMeasure hh hA hv
  obtain ⟨C, hC⟩ := hC_exists
  have hint_conv : Tendsto (fun n => ∫ x, levyRemainder h u x ∂(T n).levy) atTop
      (𝓝 (∫ x, levyRemainder h u x ∂T₀.levy)) :=
    tendsto_integral_levyRemainder (fun n => (T n).isLevyMeasure) T₀.isLevyMeasure
      hC hv hh hsphere u
  have hcombined : Tendsto (fun n =>
      (⟪u, (T n).truncDrift h⟫ : ℂ) * I -
        ((∑ i, ∑ j, u i * (T n).truncCov h i j * u j : ℝ) : ℂ) / 2 +
        ∫ x, levyRemainder h u x ∂(T n).levy) atTop
      (𝓝 ((⟪u, T₀.truncDrift h⟫ : ℂ) * I -
        ((∑ i, ∑ j, u i * T₀.truncCov h i j * u j : ℝ) : ℂ) / 2 +
        ∫ x, levyRemainder h u x ∂T₀.levy)) :=
    (hdrift_term.sub hquad_term).add hint_conv
  have hfun : (fun n => levyExponent (T n) u) = fun n =>
      (⟪u, (T n).truncDrift h⟫ : ℂ) * I -
        ((∑ i, ∑ j, u i * (T n).truncCov h i j * u j : ℝ) : ℂ) / 2 +
        ∫ x, levyRemainder h u x ∂(T n).levy := by
    funext n
    exact levyExponent_eq_levyRemainder (T n) hh u
  have hlimit : levyExponent T₀ u =
      (⟪u, T₀.truncDrift h⟫ : ℂ) * I -
        ((∑ i, ∑ j, u i * T₀.truncCov h i j * u j : ℝ) : ℂ) / 2 +
        ∫ x, levyRemainder h u x ∂T₀.levy :=
    levyExponent_eq_levyRemainder T₀ hh u
  simpa [hfun, hlimit] using hcombined

end Kallenberg.Internal.InfinitelyDivisible
