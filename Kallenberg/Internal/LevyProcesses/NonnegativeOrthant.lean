/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Orthant

/-! # The nonnegative orthant and its Lévy measures

Elementary properties of `nonnegOrthant` and of the coordinates of a Euclidean vector, and
integrability for measures supported on it. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LevyProcesses

variable {d : ℕ}

/-- The nonnegative orthant is measurable. -/
lemma measurableSet_nonnegOrthant (d : ℕ) : MeasurableSet (nonnegOrthant d) :=
  (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := d)).measurableSet

/-- Zero belongs to the nonnegative orthant. -/
lemma zero_mem_nonnegOrthant (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
  intro i
  simp

/-- The nonnegative orthant is closed under addition. -/
lemma add_mem_nonnegOrthant {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) : x + y ∈ nonnegOrthant d := by
  intro i
  simp only [PiLp.add_apply]
  exact add_nonneg (hx i) (hy i)

/-- A coordinate of a Euclidean vector is bounded by its norm. -/
lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- The squared extended norm of a Euclidean vector is the sum of the squared extended norms of
its coordinates. -/
lemma enorm_sq_eq_sum_coord (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ₑ ^ 2 = ∑ i : Fin d, ‖x i‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x), EuclideanSpace.norm_sq_eq]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm (x i), ← ENNReal.ofReal_pow (norm_nonneg (x i))]

/-- The bound `|e^{-y} - 1| ≤ 2 y` for `y ≥ 0`. -/
lemma abs_exp_neg_sub_one_le (y : ℝ) (hy : 0 ≤ y) :
    |Real.exp (-y) - 1| ≤ 2 * y := by
  by_cases h : y ≤ 1
  · have hhy : |(-y)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg hy]; exact h
    have hb := Real.abs_exp_sub_one_le hhy
    simpa [abs_neg, abs_of_nonneg hy] using hb
  · have h1 : 1 < y := lt_of_not_ge h
    have hle1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    have hpos : 0 < Real.exp (-y) := Real.exp_pos _
    rw [abs_of_nonpos (by linarith : Real.exp (-y) - 1 ≤ 0)]
    linarith

/-- The function `x ↦ e^{-⟪u, x⟫} - 1` is integrable for a measure supported on the orthant which
integrates `min ‖x‖ 1`. -/
lemma integrable_exp_neg_sub_one_orthant {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hνsupp : ν (nonnegOrthant d)ᶜ = 0)
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ nonnegOrthant d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-inner ℝ u x) - 1) ν := by
  have hνsupp_ae : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d := by
    rw [ae_iff]
    change ν (nonnegOrthant d)ᶜ = 0
    exact hνsupp
  have hmin : Integrable (fun x : EuclideanSpace ℝ (Fin d) => min ‖x‖ 1) ν :=
    Kallenberg.Internal.InfinitelyDivisible.node_integrable_min_norm_one hνint
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (2 * ‖u‖ + 1) * min ‖x‖ 1) ν := hmin.const_mul _
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards [hνsupp_ae] with x hx
  have hin : 0 ≤ inner ℝ u x :=
    Kallenberg.Internal.InfinitelyDivisible.inner_nonneg_of_mem_nonnegOrthant hu hx
  have hle1 : |Real.exp (-inner ℝ u x) - 1| ≤ 1 := by
    have hpos : 0 < Real.exp (-inner ℝ u x) := Real.exp_pos _
    have hle : Real.exp (-inner ℝ u x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hin)
    rw [abs_le]
    constructor <;> linarith
  have hle2 : |Real.exp (-inner ℝ u x) - 1| ≤ 2 * (‖u‖ * ‖x‖) := by
    have h := abs_exp_neg_sub_one_le (inner ℝ u x) hin
    have hinner : inner ℝ u x ≤ ‖u‖ * ‖x‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm u x)
    linarith
  have hmin_le : |Real.exp (-inner ℝ u x) - 1| ≤ (2 * ‖u‖ + 1) * min ‖x‖ 1 := by
    by_cases hx1 : ‖x‖ ≤ 1
    · rw [min_eq_left hx1]
      nlinarith [norm_nonneg x, norm_nonneg u]
    · have hx1' : 1 < ‖x‖ := lt_of_not_ge hx1
      rw [min_eq_right hx1'.le]
      nlinarith [norm_nonneg u]
  simpa [Real.norm_eq_abs] using hmin_le

end Kallenberg.Internal.LevyProcesses
