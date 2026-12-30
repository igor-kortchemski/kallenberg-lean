/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields
public import Kallenberg.Internal.Feller.ResolventEquation

/-! # Lebesgue measure on the half-line `ℝ≥0`

* `Iic_ae_eq_Ioc_zero`: the intervals `[0, t]` and `(0, t]` agree almost everywhere.
* `ae_pos_lebesgueNNReal`: almost every time is positive.
* `lintegral_lebesgueNNReal_add_right`: translation of an integral over the half-line.
* `lintegral_ofReal_exp_neg_mul_lebesgueNNReal`: the integral of `exp(-a t)` is `a⁻¹`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.ErgodicTheory

/-- The intervals `[0, t]` and `(0, t]` of `ℝ≥0` agree almost everywhere for Lebesgue measure. -/
theorem Iic_ae_eq_Ioc_zero (t : ℝ≥0) : Set.Iic t =ᵐ[lebesgueNNReal] Set.Ioc 0 t := by
  have : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  have h : Set.Iic t = Set.Icc 0 t := by
    ext s
    simp
  rw [h]
  exact Ioc_ae_eq_Icc.symm

/-- Almost every time in `ℝ≥0` is positive. -/
theorem ae_pos_lebesgueNNReal : ∀ᵐ t ∂lebesgueNNReal, 0 < t := by
  rw [ae_iff]
  simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0

/-- Translation of an integral over the half-line `ℝ≥0`: `∫_0^∞ F (r + t) dr = ∫_t^∞ F u du`. -/
theorem lintegral_lebesgueNNReal_add_right {F : ℝ≥0 → ℝ≥0∞} (hF : Measurable F) (t : ℝ≥0) :
    ∫⁻ r, F (r + t) ∂lebesgueNNReal = ∫⁻ u in Set.Ici t, F u ∂lebesgueNNReal := by
  have hadd : Measurable fun r : ℝ≥0 ↦ r + t := measurable_id.add_const t
  have hmap : lebesgueNNReal.map (fun r : ℝ≥0 ↦ r + t) = lebesgueNNReal.restrict (Set.Ici t) := by
    ext B hB
    rw [Measure.map_apply hadd hB, Measure.restrict_apply hB]
    exact lebesgueNNReal_preimage_add t B
  rw [← hmap, lintegral_map hF hadd]

/-- For `a > 0`, the integral of `exp(-a t)` over the half-line `ℝ≥0` is `a⁻¹`. -/
theorem lintegral_ofReal_exp_neg_mul_lebesgueNNReal {a : ℝ≥0} (ha : 0 < a) :
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) ∂lebesgueNNReal = (a : ℝ≥0∞)⁻¹ := by
  have haR : (0 : ℝ) < a := ha
  simp only [← neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (Kallenberg.Internal.Feller.integrable_exp_weight haR)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), Kallenberg.Internal.Feller.integral_exp_weight haR,
    ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, ENNReal.coe_inv ha.ne']

end Kallenberg.Internal.ErgodicTheory
