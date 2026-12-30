/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Auxiliary results: Mean with positive-integer support

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LongExcursionRows`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The Cauchy product of two geometric series in `ℝ≥0∞`, written as the diagonal sum. -/
private lemma geom_tsum_succ_mul (q : ℝ≥0∞) :
    (∑' i : ℕ, q ^ i) * (∑' j : ℕ, q ^ j) = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * q ^ n := by
  let fiberEquiv : (n : ℕ) → Fin (n + 1) ≃ {p : ℕ × ℕ | p.1 + p.2 = n} := fun n =>
    { toFun := fun k => ⟨(k.1, n - k.1), by
        exact Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)⟩
      invFun := fun p => ⟨p.1.1, by
        have hp : p.1.1 + p.1.2 = n := p.2
        omega⟩
      left_inv := fun k => by
        ext
        simp
      right_inv := fun p => by
        ext
        · rfl
        · change n - p.1.1 = p.1.2
          have hp : p.1.1 + p.1.2 = n := p.2
          omega }
  have hfib (n : ℕ) :
      (∑' p : {p : ℕ × ℕ | p.1 + p.2 = n}, q ^ p.1.1 * q ^ p.1.2) =
        ((n + 1 : ℕ) : ℝ≥0∞) * q ^ n := by
    rw [← Equiv.tsum_eq (fiberEquiv n) (fun p : {p : ℕ × ℕ | p.1 + p.2 = n} =>
      q ^ p.1.1 * q ^ p.1.2)]
    trans ∑' _k : Fin (n + 1), q ^ n
    · apply tsum_congr
      intro k
      change q ^ k.1 * q ^ (n - k.1) = q ^ n
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)]
    · rw [tsum_fintype]
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    (∑' i : ℕ, q ^ i) * (∑' j : ℕ, q ^ j)
        = ∑' i : ℕ, ∑' j : ℕ, q ^ i * q ^ j := by
            rw [← ENNReal.tsum_mul_right]
            apply tsum_congr
            intro i
            rw [← ENNReal.tsum_mul_left]
    _ = ∑' p : ℕ × ℕ, q ^ p.1 * q ^ p.2 := ENNReal.tsum_prod.symm
    _ = ∑' n : ℕ, ∑' p : {p : ℕ × ℕ | p.1 + p.2 = n}, q ^ p.1.1 * q ^ p.1.2 := by
          exact (ENNReal.tsum_fiberwise (fun p : ℕ × ℕ => q ^ p.1 * q ^ p.2)
            (fun p : ℕ × ℕ => p.1 + p.2)).symm
    _ = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * q ^ n := tsum_congr hfib

/-- The mean of the distribution of `n + 1` for `geometricMeasure p`, with `p ≠ 0`,
is `1 / p`. -/
private lemma lintegral_geometricMeasure_succ {p : unitInterval} (hp : p ≠ 0) :
    ∫⁻ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ∂geometricMeasure p = (ENNReal.ofReal (p : ℝ))⁻¹ := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hq_nonneg : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  let q : ℝ≥0∞ := ENNReal.ofReal (1 - (p : ℝ))
  let r : ℝ≥0∞ := ENNReal.ofReal (p : ℝ)
  have hq_eq : q = 1 - r := by
    change ENNReal.ofReal (1 - (p : ℝ)) = 1 - ENNReal.ofReal (p : ℝ)
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (le_of_lt hp_pos)]
  have hr_le_one : r ≤ 1 := ENNReal.ofReal_le_one.mpr p.2.2
  have hterm (n : ℕ) :
      ((n + 1 : ℕ) : ℝ≥0∞) * geometricMeasure p {n} =
        ((n + 1 : ℕ) : ℝ≥0∞) * (q ^ n * r) := by
    rw [geometricMeasure_singleton hp]
    congr 1
    change ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) =
      ENNReal.ofReal (1 - (p : ℝ)) ^ n * ENNReal.ofReal (p : ℝ)
    rw [ENNReal.ofReal_mul (pow_nonneg hq_nonneg n), ENNReal.ofReal_pow hq_nonneg]
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mpr hp_pos
  have hr_ne_zero : r ≠ 0 := ne_of_gt hr_pos
  have hr_ne_top : r ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    ∫⁻ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ∂geometricMeasure p
        = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * geometricMeasure p {n} := by
            rw [lintegral_countable']
    _ = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * (q ^ n * r) := tsum_congr hterm
    _ = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ≥0∞) * q ^ n) * r := by
          apply tsum_congr
          intro n
          rw [mul_assoc]
    _ = (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * q ^ n) * r := ENNReal.tsum_mul_right
    _ = ((∑' i : ℕ, q ^ i) * (∑' j : ℕ, q ^ j)) * r := by rw [geom_tsum_succ_mul]
    _ = (((1 - q)⁻¹) * (1 - q)⁻¹) * r := by
          simp only [ENNReal.tsum_geometric]
    _ = r⁻¹ := by
          rw [hq_eq]
          have hsub : (1 : ℝ≥0∞) - (1 - r) = r :=
            ENNReal.sub_sub_cancel ENNReal.one_ne_top hr_le_one
          rw [hsub, mul_assoc, ENNReal.inv_mul_cancel hr_ne_zero hr_ne_top, mul_one]

/-- [kallenberg2021], Lemma 29.9: in the case of a positive-integer support, the mean of `κ` is
`1 / p`, a number in `[1, ∞)`. -/
theorem lintegral_eq_inv_of_hasLaw_geometricMeasure_succ {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {κ : Ω → ℕ∞} {p : unitInterval} (hp : p ≠ 0)
    (hκ : HasLaw κ ((geometricMeasure p).map fun n : ℕ ↦ ((n + 1 : ℕ) : ℕ∞)) P) :
    ∫⁻ ω, (κ ω : ℝ≥0∞) ∂P = (ENNReal.ofReal p)⁻¹ ∧ 1 ≤ (ENNReal.ofReal p)⁻¹ ∧
      (ENNReal.ofReal p)⁻¹ < ∞ := by
  have hcoe_meas : Measurable (fun x : ℕ∞ => (x : ℝ≥0∞)) := by fun_prop
  have hsucc_meas : Measurable (fun n : ℕ => ((n + 1 : ℕ) : ℕ∞)) := by fun_prop
  have hInt : ∫⁻ ω, (κ ω : ℝ≥0∞) ∂P =
      ∫⁻ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ∂geometricMeasure p := by
    calc
      ∫⁻ ω, (κ ω : ℝ≥0∞) ∂P
          = ∫⁻ x : ℕ∞, (x : ℝ≥0∞) ∂(P.map κ) := by
              symm
              exact lintegral_map' hcoe_meas.aemeasurable hκ.aemeasurable
      _ = ∫⁻ x : ℕ∞, (x : ℝ≥0∞) ∂((geometricMeasure p).map
            fun n : ℕ ↦ ((n + 1 : ℕ) : ℕ∞)) := by rw [hκ.map_eq]
      _ = ∫⁻ n : ℕ, (((n + 1 : ℕ) : ℕ∞) : ℝ≥0∞) ∂geometricMeasure p :=
            lintegral_map hcoe_meas hsucc_meas
      _ = ∫⁻ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ∂geometricMeasure p := by simp
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hr_pos : 0 < ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_pos.mpr hp_pos
  have hr_le_one : ENNReal.ofReal (p : ℝ) ≤ 1 := ENNReal.ofReal_le_one.mpr p.2.2
  refine ⟨by rw [hInt, lintegral_geometricMeasure_succ hp], ?_, ?_⟩
  · exact ENNReal.one_le_inv.mpr hr_le_one
  · exact ENNReal.inv_lt_top.mpr hr_pos

end Kallenberg.Internal.LocalTime
