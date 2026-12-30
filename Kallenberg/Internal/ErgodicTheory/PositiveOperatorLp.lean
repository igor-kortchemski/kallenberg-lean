/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators

/-! # Birkhoff sums of an operator on `L^p`, and positive operators

For a continuous linear map `T` of `L^p`, the sums `S_n f = ∑_{k < n} T^k f` are
`birkhoffSum T id n f`.

* `birkhoffSum_succ_eq_add_map`, `birkhoffSum_add`, `birkhoffSum_sub`, `birkhoffSum_smul`: the
  algebra of the sums `S_n f`.
* `ae_birkhoffSum_eq_sum`, `ae_birkhoffSum_sub_apply`, `ae_birkhoffSum_smul_apply`: their values,
  almost everywhere.
* `iterate_nonneg`, `abs_iterate_le`, `ae_birkhoffSum_nonneg_and_monotone`: positive operators. The
  monotonicity of a positive operator is Mathlib's `monotone_iff_map_nonneg`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

section General

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}

/-! ### Algebra of the sums `S_n f` -/

/-- The sums `S_n` commute with the operator: `S_n (T f) = T (S_n f)`. -/
theorem birkhoffSum_map (f : Lp ℝ p μ) (n : ℕ) : birkhoffSum T id n (T f) = T (birkhoffSum T id n f) := by
  rw [← birkhoffSum_comp_apply T id n f, map_birkhoffSum]
  rfl

/-- The recursion `S_{n+1} f = f + T (S_n f)` for the Birkhoff sums of a linear operator. -/
theorem birkhoffSum_succ_eq_add_map (f : Lp ℝ p μ) (n : ℕ) :
    birkhoffSum T id (n + 1) f = f + T (birkhoffSum T id n f) := by
  rw [birkhoffSum_succ_apply', id_eq, birkhoffSum_map]

/-- The Birkhoff sum `S_n f` is additive in `f`. -/
theorem birkhoffSum_add (f g : Lp ℝ p μ) (n : ℕ) :
    birkhoffSum T id n (f + g) = birkhoffSum T id n f + birkhoffSum T id n g := by
  simp only [birkhoffSum, id_eq, iterate_map_add]
  rw [Finset.sum_add_distrib]

/-- The Birkhoff sum `S_n f` respects subtraction in `f`. -/
theorem birkhoffSum_sub (f g : Lp ℝ p μ) (n : ℕ) :
    birkhoffSum T id n (f - g) = birkhoffSum T id n f - birkhoffSum T id n g := by
  simp only [birkhoffSum, id_eq, iterate_map_sub]
  rw [Finset.sum_sub_distrib]

/-- The Birkhoff sum `S_n f` is homogeneous in `f`. -/
theorem birkhoffSum_smul (c : ℝ) (f : Lp ℝ p μ) (n : ℕ) :
    birkhoffSum T id n (c • f) = c • birkhoffSum T id n f := by
  have hiter (k : ℕ) : T^[k] (c • f) = c • T^[k] f :=
    ((show Function.Semiconj (c • · : Lp ℝ p μ → Lp ℝ p μ) T T from fun g ↦ (map_smul T c g).symm).iterate_right k f).symm
  simp only [birkhoffSum, id_eq, hiter]
  rw [Finset.smul_sum]

/-- Almost everywhere, the values of `S_n (f - g)` are the differences of the values of `S_n f` and
`S_n g`, for all `n`. -/
theorem ae_birkhoffSum_sub_apply (f g : Lp ℝ p μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ, (birkhoffSum T id n (f - g) : Lp ℝ p μ) s =
      (birkhoffSum T id n f : Lp ℝ p μ) s - (birkhoffSum T id n g : Lp ℝ p μ) s := by
  refine ae_all_iff.2 fun n ↦ ?_
  rw [birkhoffSum_sub]
  exact Lp.coeFn_sub _ _

/-- Almost everywhere, the values of `S_n (c • g)` are `c` times the values of `S_n g`, for all `n`.
-/
theorem ae_birkhoffSum_smul_apply (c : ℝ) (g : Lp ℝ p μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ, (birkhoffSum T id n (c • g) : Lp ℝ p μ) s = c * (birkhoffSum T id n g : Lp ℝ p μ) s := by
  refine ae_all_iff.2 fun n ↦ ?_
  rw [birkhoffSum_smul]
  exact Lp.coeFn_smul _ _

/-! ### Positive operators -/

omit [Fact (1 ≤ p)] in
/-- A nonnegative multiple of a nonnegative class is nonnegative. -/
theorem const_smul_nonneg {a : ℝ} (ha : 0 ≤ a) {u : Lp ℝ p μ} (hu : 0 ≤ u) : 0 ≤ a • u := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [(Lp.coeFn_nonneg u).mpr hu, Lp.coeFn_smul a u] with s hs hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg ha hs

/-- Iterates of a positive operator preserve nonnegativity. -/
theorem iterate_nonneg (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {g : Lp ℝ p μ} (hg : 0 ≤ g) (k : ℕ) :
    0 ≤ (T^[k] g : Lp ℝ p μ) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT (T^[k] g) ih

/-- For a positive operator, `|T^k f| ≤ T^k |f|`. -/
theorem abs_iterate_le (hT : ∀ f, 0 ≤ f → 0 ≤ T f) (f : Lp ℝ p μ) (k : ℕ) : |T^[k] f| ≤ T^[k] |f| := by
  have hmono : Monotone T^[k] := ((monotone_iff_map_nonneg T).2 hT).iterate k
  refine abs_le'.2 ⟨hmono (le_abs_self f), ?_⟩
  rw [← iterate_map_neg]
  exact hmono (neg_le_abs f)

/-- Almost everywhere, the Birkhoff sum `S_n f` is the sum of the pointwise values of the iterates
`T^k f`, for all `n`. -/
theorem ae_birkhoffSum_eq_sum (f : Lp ℝ p μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ, (birkhoffSum T id n f : Lp ℝ p μ) s = ∑ k ∈ Finset.range n, (T^[k] f : Lp ℝ p μ) s := by
  rw [ae_all_iff]
  intro n
  filter_upwards [Lp.coeFn_finsetSum (Finset.range n) (fun k => (T^[k] f : Lp ℝ p μ))] with s hs
  simpa [birkhoffSum] using hs

/-- Almost everywhere, the values of `S_n g` are nonnegative and nondecreasing in `n`, for `g ≥ 0`
and a positive operator. -/
theorem ae_birkhoffSum_nonneg_and_monotone (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {g : Lp ℝ p μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, (∀ n : ℕ, 0 ≤ (birkhoffSum T id n g : Lp ℝ p μ) s) ∧
      Monotone fun n : ℕ ↦ (birkhoffSum T id n g : Lp ℝ p μ) s := by
  filter_upwards [ae_birkhoffSum_eq_sum (T := T) g,
    ae_all_iff.2 fun k : ℕ ↦ (Lp.coeFn_nonneg _).mpr (iterate_nonneg hT hg k)] with s hs hk
  simp only [Pi.zero_apply] at hk
  refine ⟨fun n ↦ ?_, monotone_nat_of_le_succ fun n ↦ ?_⟩
  · rw [hs n]
    exact Finset.sum_nonneg fun k _ ↦ hk k
  · rw [hs n, hs (n + 1), Finset.sum_range_succ]
    exact le_add_of_nonneg_right (hk n)

end General

section IntegrableFunctions

variable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- The integral of a nonnegative class of `L¹` is its norm. -/
theorem integral_eq_norm_of_nonneg (u : Lp ℝ 1 μ) (hu : 0 ≤ u) : ∫ s, u s ∂μ = ‖u‖ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.coeFn_nonneg u).mpr hu] with s hs
  exact (Real.norm_of_nonneg hs).symm

end IntegrableFunctions

end Kallenberg.Internal.ErgodicTheory
