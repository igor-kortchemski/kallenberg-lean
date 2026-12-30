/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Auxiliary results: Growth of the Gaussian square integral

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus
namespace Oscillation

noncomputable section

private def c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private def A : ℝ → ℝ := fun x =>
  Real.exp (x ^ 2) / 2 + Real.sin (2 * Real.exp (x ^ 2)) / 4

private lemma c_pos : 0 < c := by
  unfold c
  positivity

private lemma hasDerivAt_A (x : ℝ) :
    HasDerivAt A (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (y ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x :=
    by exact (Real.hasDerivAt_exp (x ^ 2)).comp x hsq
  have h1 :
      HasDerivAt (fun y : ℝ => Real.exp (y ^ 2) / 2) (Real.exp (x ^ 2) * (2 * x) / 2) x :=
    hexp.div_const 2
  have hscale : HasDerivAt (fun y : ℝ => 2 * Real.exp (y ^ 2))
      (2 * (Real.exp (x ^ 2) * (2 * x))) x :=
    hexp.const_mul 2
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.exp (y ^ 2)))
      (Real.cos (2 * Real.exp (x ^ 2)) * (2 * (Real.exp (x ^ 2) * (2 * x)))) x :=
    by exact (Real.hasDerivAt_sin (2 * Real.exp (x ^ 2))).comp x hscale
  have h2 : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.exp (y ^ 2)) / 4)
      (Real.cos (2 * Real.exp (x ^ 2)) * (2 * (Real.exp (x ^ 2) * (2 * x))) / 4) x :=
    hsin.div_const 4
  have hadd := h1.add h2
  convert hadd using 1
  · ext y
    simp only [A, Pi.add_apply]
  · rw [Real.cos_two_mul]
    ring_nf

private lemma pointwise_ineq (x : ℝ) (hx : 1 ≤ x) :
    gaussianPDFReal 0 1 x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2
      ≥ 2 * c * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2) := by
  have hc : 0 < c := c_pos
  have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have hexp_le : Real.exp (x ^ 2) ≤ Real.exp (3 * x ^ 2 / 2) := by
    calc
      Real.exp (x ^ 2) = 1 * Real.exp (x ^ 2) := (one_mul _).symm
      _ ≤ Real.exp (x ^ 2 / 2) * Real.exp (x ^ 2) := by
        exact mul_le_mul_of_nonneg_right (Real.one_le_exp (by positivity)) (le_of_lt hexp_pos)
      _ = Real.exp (x ^ 2 / 2 + x ^ 2) := (Real.exp_add _ _).symm
      _ = Real.exp (3 * x ^ 2 / 2) := by congr 1; ring_nf
  have hE : Real.exp (-(x - 0) ^ 2 / (2 * 1)) * Real.exp (x ^ 2) ^ 2
      = Real.exp (3 * x ^ 2 / 2) := by
    have hsq : Real.exp (x ^ 2) ^ 2 = Real.exp (2 * x ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring_nf
    rw [hsq, ← Real.exp_add]
    congr 1
    ring_nf
  have hRHS :
      gaussianPDFReal 0 1 x * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2
        = 4 * c * x ^ 2 * Real.exp (3 * x ^ 2 / 2) * Real.cos (Real.exp (x ^ 2)) ^ 2 := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    unfold c
    rw [← hE]
    ring_nf
  rw [hRHS]
  have hstep1 : 2 * c * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2)
      = 4 * c * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2 := by ring_nf
  rw [hstep1]
  have hxle : x ≤ x ^ 2 := by nlinarith [hx]
  have hK : 0 ≤ 4 * c * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2 := by positivity
  have h1 : 4 * c * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2
      ≤ 4 * c * x ^ 2 * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2 := by
    calc
      4 * c * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2
          = x * (4 * c * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2) := by ring_nf
      _ ≤ x ^ 2 * (4 * c * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right hxle hK
      _ = 4 * c * x ^ 2 * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2 := by ring_nf
  have hL : 0 ≤ 4 * c * x ^ 2 * Real.cos (Real.exp (x ^ 2)) ^ 2 := by positivity
  have h2 : 4 * c * x ^ 2 * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2
      ≤ 4 * c * x ^ 2 * Real.exp (3 * x ^ 2 / 2) * Real.cos (Real.exp (x ^ 2)) ^ 2 := by
    calc
      4 * c * x ^ 2 * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2
          = Real.exp (x ^ 2) * (4 * c * x ^ 2 * Real.cos (Real.exp (x ^ 2)) ^ 2) := by ring_nf
      _ ≤ Real.exp (3 * x ^ 2 / 2) * (4 * c * x ^ 2 * Real.cos (Real.exp (x ^ 2)) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le hL
      _ = 4 * c * x ^ 2 * Real.exp (3 * x ^ 2 / 2) * Real.cos (Real.exp (x ^ 2)) ^ 2 := by ring_nf
  exact le_trans h1 h2

private lemma integral_lower (R : ℝ) (hR : 1 ≤ R) :
    2 * c * (A R - A 1) ≤
      ∫ x in Set.Ioc 1 R, (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2
        ∂gaussianReal 0 1 := by
  let g : ℝ → ℝ := fun x =>
    (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2
  have hconv : (∫ x in Set.Ioc 1 R, g x ∂gaussianReal 0 1)
      = ∫ x in Set.Ioc 1 R, gaussianPDFReal 0 1 x * g x := by
    calc
      (∫ x in Set.Ioc 1 R, g x ∂gaussianReal 0 1)
          = ∫ x, (Set.Ioc 1 R).indicator g x ∂gaussianReal 0 1 :=
              (integral_indicator measurableSet_Ioc).symm
      _ = ∫ x, gaussianPDFReal 0 1 x • (Set.Ioc 1 R).indicator g x := by
              exact integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)
      _ = ∫ x, (Set.Ioc 1 R).indicator (fun x => gaussianPDFReal 0 1 x * g x) x := by
              apply integral_congr_ae
              filter_upwards with x
              by_cases hx : x ∈ Set.Ioc 1 R
              · simp [Set.indicator_of_mem hx, smul_eq_mul]
              · simp [Set.indicator_of_notMem hx]
      _ = ∫ x in Set.Ioc 1 R, gaussianPDFReal 0 1 x * g x :=
              integral_indicator measurableSet_Ioc
  have hint_eq : (∫ x in (1 : ℝ)..R, g x ∂gaussianReal 0 1)
      = ∫ x in (1 : ℝ)..R, gaussianPDFReal 0 1 x * g x := by
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    exact hconv
  have hpdfcont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hgcont : Continuous g := by
    unfold g
    fun_prop
  have hpt : ∀ x ∈ Set.Icc (1 : ℝ) R,
      gaussianPDFReal 0 1 x * g x ≥
        2 * c * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2) := by
    intro x hx
    exact pointwise_ineq x hx.1
  have hmono : (∫ x in (1 : ℝ)..R,
        2 * c * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2))
      ≤ ∫ x in (1 : ℝ)..R, gaussianPDFReal 0 1 x * g x := by
    apply intervalIntegral.integral_mono_on hR
    · exact Continuous.intervalIntegrable (by fun_prop) 1 R
    · exact Continuous.intervalIntegrable (hpdfcont.mul hgcont) 1 R
    · exact hpt
  have hFTC : (∫ x in (1 : ℝ)..R,
        2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2) = A R - A 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _hx
      exact hasDerivAt_A x
    · exact Continuous.intervalIntegrable (by fun_prop) 1 R
  have hfactor : (∫ x in (1 : ℝ)..R,
        2 * c * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2))
      = 2 * c * (A R - A 1) := by
    rw [intervalIntegral.integral_const_mul, hFTC]
  calc
    2 * c * (A R - A 1)
        = ∫ x in (1 : ℝ)..R,
            2 * c * (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2)) ^ 2) :=
            hfactor.symm
    _ ≤ ∫ x in (1 : ℝ)..R, gaussianPDFReal 0 1 x * g x := hmono
    _ = ∫ x in (1 : ℝ)..R, g x ∂gaussianReal 0 1 := hint_eq.symm
    _ = ∫ x in Set.Ioc 1 R, g x ∂gaussianReal 0 1 := intervalIntegral.integral_of_le hR

/-- For any real constant `C`, the integral against the standard Gaussian law of the
squared oscillation integrand over `(1, R]` exceeds `C` for some `R ≥ 1`. -/
theorem large (C : ℝ) : ∃ R : ℝ, 1 ≤ R ∧
    C < ∫ x in Set.Ioc 1 R,
      (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2 ∂gaussianReal 0 1 := by
  let A1 : ℝ := A 1
  let B : ℝ := max 1 (max 0 (2 * (C / (2 * c) + A1 - 1 / 4)))
  obtain ⟨n, hn⟩ := exists_nat_gt B
  refine ⟨(n : ℝ), ?_, ?_⟩
  · have h1leB : (1 : ℝ) ≤ B := le_max_left _ _
    exact le_of_lt (lt_of_le_of_lt h1leB hn)
  · have hR1 : (1 : ℝ) ≤ n := by
      have h1leB : (1 : ℝ) ≤ B := le_max_left _ _
      exact le_of_lt (lt_of_le_of_lt h1leB hn)
    have hRsq_ge : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hR1]
    have hB_ge : 2 * (C / (2 * c) + A1 - 1 / 4) ≤ B := by
      exact le_trans (le_max_right 0 _) (le_max_right 1 _)
    have hR_ge : 2 * (C / (2 * c) + A1 - 1 / 4) < (n : ℝ) := lt_of_le_of_lt hB_ge hn
    have hRsq_gt : 2 * (C / (2 * c) + A1 - 1 / 4) < (n : ℝ) ^ 2 :=
      lt_of_lt_of_le hR_ge hRsq_ge
    have hc : 0 < c := c_pos
    have hC_lt : C < 2 * c * ((n : ℝ) ^ 2 / 2 + 1 / 4 - A1) := by
      have hdiv : C / (2 * c) < (n : ℝ) ^ 2 / 2 + 1 / 4 - A1 := by linarith
      have := (div_lt_iff₀ (by linarith : 0 < 2 * c)).mp hdiv
      linarith [mul_comm ((n : ℝ) ^ 2 / 2 + 1 / 4 - A1) (2 * c)]
    have hA_R : ((n : ℝ) ^ 2 / 2 + 1 / 4) ≤ A (n : ℝ) := by
      unfold A
      have hexp : (n : ℝ) ^ 2 + 1 ≤ Real.exp ((n : ℝ) ^ 2) := Real.add_one_le_exp _
      have hsin : -1 ≤ Real.sin (2 * Real.exp ((n : ℝ) ^ 2)) := Real.neg_one_le_sin _
      linarith
    have hbound : 2 * c * ((n : ℝ) ^ 2 / 2 + 1 / 4 - A1) ≤
        2 * c * (A (n : ℝ) - A1) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith : 0 ≤ 2 * c)
    have hint := integral_lower (n : ℝ) hR1
    calc
      C < 2 * c * ((n : ℝ) ^ 2 / 2 + 1 / 4 - A1) := hC_lt
      _ ≤ 2 * c * (A (n : ℝ) - A1) := hbound
      _ = 2 * c * (A (n : ℝ) - A 1) := by rfl
      _ ≤ ∫ x in Set.Ioc 1 (n : ℝ),
            (2 * x * Real.exp (x ^ 2) * Real.cos (Real.exp (x ^ 2))) ^ 2
              ∂gaussianReal 0 1 := hint

end

end Oscillation
end Kallenberg.Internal.MalliavinCalculus
