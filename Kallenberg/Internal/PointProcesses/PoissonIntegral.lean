/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks

/-! # Auxiliary results: finiteness of the integral with respect to a Poisson process -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-- For a Poisson process `ξ` with intensity `μ` and a measurable function `f ≥ 0` with finite
values, `ξ f` is almost surely finite iff `μ (f ∧ 1) < ∞`. The intensity need not be finite on
bounded sets. -/
lemma ae_lintegral_lt_top_iff_of_isPoissonProcess {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P)
    {f : S → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ s, f s ≠ ∞) :
    (∀ᵐ ω ∂P, ∫⁻ s, f s ∂ξ ω < ∞) ↔ ∫⁻ s, min (f s) 1 ∂μ < ∞ := by
  have := isProbabilityMeasure_of_isPoissonProcess hξ
  constructor
  · intro hX
    have hA : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ ≠ ∞ := by
      intro hA
      have hInt : ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω) ∂P = 1 := by
        rw [lintegral_oneSubExpNeg_poisson hξ hf, hA, oneSubExpNeg_top]
      have hlt : ∀ᵐ ω ∂P, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ ω) < 1 := by
        filter_upwards [hX] with ω hω
        rw [← ENNReal.coe_toNNReal hω.ne]
        exact oneSubExpNeg_coe_lt_one _
      have hstrict := lintegral_strict_mono (μ := P) (IsProbabilityMeasure.ne_zero P)
        measurable_const.aemeasurable (hInt ▸ ENNReal.one_ne_top) hlt
      rw [hInt] at hstrict
      simp at hstrict
    calc ∫⁻ s, min (f s) 1 ∂μ ≤ ∫⁻ s, 2 * ENNReal.oneSubExpNeg (f s) ∂μ :=
          lintegral_mono fun s ↦ min_le_two_mul_oneSubExpNeg (f s)
      _ = 2 * ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ := lintegral_const_mul' _ _ (by norm_num)
      _ < ∞ := ENNReal.mul_lt_top (by norm_num) hA.lt_top
  · intro hmin
    let c : ℕ → ℝ≥0∞ := fun n ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hc : Tendsto c atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hc0 (n : ℕ) : c n ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    have hc1 (n : ℕ) : c n ≤ 1 := ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_pos n)
    have hcm (n : ℕ) : Measurable fun s ↦ c n * f s := hf.const_mul _
    have hlim : Tendsto (fun n ↦ ∫⁻ s, ENNReal.oneSubExpNeg (c n * f s) ∂μ) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ ↦ 0) (fun s ↦ min (f s) 1)
        (fun n ↦ measurable_oneSubExpNeg.comp (hcm n))
        (fun n ↦ .of_forall fun s ↦ le_min
          ((oneSubExpNeg_le_self _).trans (mul_le_of_le_one_left' (hc1 n))) (oneSubExpNeg_le_one _))
        hmin.ne (.of_forall fun s ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using ENNReal.Tendsto.mul_const hc (Or.inr (hfin s))) (fun _ ↦ zero_le)
          fun _ ↦ oneSubExpNeg_le_self _)
      simpa using h
    let B : Set Ω := {ω | ∫⁻ s, f s ∂ξ ω = ∞}
    have hB : MeasurableSet B :=
      ((Measure.measurable_lintegral hf).comp hξ.measurable) (measurableSet_singleton ∞)
    have hPB (n : ℕ) : P B ≤ ∫⁻ s, ENNReal.oneSubExpNeg (c n * f s) ∂μ := by
      calc P B = ∫⁻ ω, B.indicator 1 ω ∂P := (lintegral_indicator_one hB).symm
        _ ≤ ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, c n * f s ∂ξ ω) ∂P := by
          refine lintegral_mono (Set.indicator_le' (fun ω hω ↦ ?_) fun _ _ ↦ zero_le)
          have hω' : ∫⁻ s, f s ∂ξ ω = ∞ := hω
          rw [lintegral_const_mul _ hf, hω', ENNReal.mul_top (hc0 n), oneSubExpNeg_top, Pi.one_apply]
        _ = ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (c n * f s) ∂μ) :=
          lintegral_oneSubExpNeg_poisson hξ (hcm n)
        _ ≤ _ := oneSubExpNeg_le_self _
    have h0 : P B = 0 := le_zero_iff.1 (ge_of_tendsto' hlim hPB)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω using lt_top_iff_ne_top.2 hω

end Kallenberg.Internal.PointProcesses
