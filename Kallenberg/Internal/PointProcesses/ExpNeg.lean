/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LimitTheorems.LindebergFeller
public import Kallenberg.Internal.LimitTheorems.PoissonConvergence
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.PointProcesses.PoissonIntegralDefinitions

/-! # The functions `e^{-x}`, `1 - e^{-x}` and `-log x` on `[0, ∞]`

Elementary facts on `ENNReal.expNeg`, `ENNReal.oneSubExpNeg` and `ENNReal.negLog`, used for Laplace
functionals. The facts on `ENNReal.expNeg` proved for Chapter 6 are exported to the namespace of
this chapter, not proved again. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

export Kallenberg.Internal.LimitTheorems.Lind (continuous_expNeg expNeg_nonneg expNeg_le_one expNeg_anti expNeg_zero)
export ENNReal (expNeg_top expNeg_add expNeg_sum expNeg_ofReal)

/-! ### The function `e^{-x}` with real values -/

/-- The function `x ↦ e^{-x}` is measurable on `[0, ∞]`. -/
lemma measurable_expNeg : Measurable (ENNReal.expNeg : ℝ≥0∞ → ℝ) := continuous_expNeg.measurable

/-- The number `e^{-x}` is positive exactly when `x` is finite. -/
lemma expNeg_pos_iff (x : ℝ≥0∞) : 0 < ENNReal.expNeg x ↔ x ≠ ∞ := by
  by_cases hx : x = ∞
  · simp [hx, ENNReal.expNeg]
  · simp [ENNReal.expNeg, hx, Real.exp_pos]

/-- The function `x ↦ -log x`, with values in `[0, ∞]`, is measurable. -/
lemma measurable_negLog : Measurable (ENNReal.negLog : ℝ → ℝ≥0∞) := by
  classical
  unfold ENNReal.negLog
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (ENNReal.measurable_ofReal.comp (measurable_neg.comp Real.measurable_log))

/-! ### The function `e^{-x}` with values in `[0, ∞]` -/

/-- The function `x ↦ e^{-x}` from `[0, ∞]` to `[0, ∞]`. -/
noncomputable def expNegENN (x : ℝ≥0∞) : ℝ≥0∞ := EReal.exp (-(x : EReal))

/-- The function `1 - e^{-x}` in terms of `expNegENN`. -/
lemma oneSubExpNeg_eq_expNegENN (x : ℝ≥0∞) : ENNReal.oneSubExpNeg x = 1 - expNegENN x := rfl

/-- The two versions of `e^{-x}`, in `[0, ∞]` and in `ℝ`, agree. -/
lemma expNegENN_eq_ofReal_expNeg (x : ℝ≥0∞) : expNegENN x = ENNReal.ofReal (ENNReal.expNeg x) := by
  rw [expNegENN]
  by_cases hx : x = ∞
  · simp [hx, ENNReal.expNeg]
  · simp only [ENNReal.expNeg, hx, ite_false]
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_neg, EReal.exp_coe]

/-- For finite `x`, `expNegENN x` is given by the real exponential. -/
lemma expNegENN_eq_ofReal_exp_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ∞) :
    expNegENN x = ENNReal.ofReal (Real.exp (-x.toReal)) := by
  rw [expNegENN_eq_ofReal_expNeg]
  simp only [ENNReal.expNeg, hx, ite_false]

/-- `e^{-0} = 1`. -/
lemma expNegENN_zero : expNegENN 0 = 1 := by simp [expNegENN]

/-- `e^{-∞} = 0`. -/
lemma expNegENN_top : expNegENN ∞ = 0 := by simp [expNegENN]

/-- `e^{-x} ≤ 1`. -/
lemma expNegENN_le_one (x : ℝ≥0∞) : expNegENN x ≤ 1 := by
  rw [expNegENN_eq_ofReal_expNeg, ENNReal.ofReal_le_one]
  exact expNeg_le_one x

/-- The function `x ↦ e^{-x}` is nonincreasing. -/
lemma expNegENN_antitone : Antitone expNegENN := by
  intro x y hxy
  rw [expNegENN_eq_ofReal_expNeg, expNegENN_eq_ofReal_expNeg]
  exact ENNReal.ofReal_le_ofReal (expNeg_anti hxy)

/-- `e^{-(a + b)} = e^{-a} e^{-b}`. -/
lemma expNegENN_add (a b : ℝ≥0∞) : expNegENN (a + b) = expNegENN a * expNegENN b := by
  simp only [expNegENN_eq_ofReal_expNeg]
  rw [expNeg_add, ENNReal.ofReal_mul (expNeg_nonneg a)]

/-- The function `x ↦ e^{-x}` takes finite sums to products. -/
lemma expNegENN_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    expNegENN (∑ i ∈ s, f i) = ∏ i ∈ s, expNegENN (f i) := by
  simp only [expNegENN_eq_ofReal_expNeg]
  rw [expNeg_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ expNeg_nonneg (f i)]

/-- Along a nondecreasing sequence `a n`, `e^{-a n}` tends to `e^{-sup a}`. -/
lemma expNegENN_tendsto_iSup {a : ℕ → ℝ≥0∞} (hmono : Monotone a) :
    Tendsto (fun n ↦ expNegENN (a n)) atTop (𝓝 (expNegENN (⨆ n, a n))) := by
  simp only [expNegENN_eq_ofReal_expNeg]
  exact ((ENNReal.continuous_ofReal.comp continuous_expNeg).tendsto _).comp (tendsto_atTop_iSup hmono)

/-- For a nondecreasing sequence `a n`, `e^{-sup a}` is the infimum of the `e^{-a n}`. -/
lemma expNegENN_iSup {a : ℕ → ℝ≥0∞} (hmono : Monotone a) :
    expNegENN (⨆ n, a n) = ⨅ n, expNegENN (a n) :=
  tendsto_nhds_unique (expNegENN_tendsto_iSup hmono)
    (tendsto_atTop_iInf fun _ _ hmn ↦ expNegENN_antitone (hmono hmn))

/-! ### The function `1 - e^{-x}` -/

/-- The two versions of `1 - e^{-x}`, in `[0, ∞]` and in `ℝ`, agree. -/
lemma oneSubExpNeg_eq_ofReal (x : ℝ≥0∞) :
    ENNReal.oneSubExpNeg x = ENNReal.ofReal (1 - ENNReal.expNeg x) := by
  rw [oneSubExpNeg_eq_expNegENN, expNegENN_eq_ofReal_expNeg, ENNReal.ofReal_sub _ (expNeg_nonneg x),
    ENNReal.ofReal_one]

/-- The function `1 - e^{-x}` at a real number `x ≥ 0`. -/
lemma oneSubExpNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.oneSubExpNeg (ENNReal.ofReal x) = ENNReal.ofReal (1 - Real.exp (-x)) := by
  rw [oneSubExpNeg_eq_ofReal, expNeg_ofReal hx]

/-- `1 - e^{-0} = 0`. -/
lemma oneSubExpNeg_zero : ENNReal.oneSubExpNeg 0 = 0 := by simp [ENNReal.oneSubExpNeg]

/-- `1 - e^{-∞} = 1`. -/
lemma oneSubExpNeg_top : ENNReal.oneSubExpNeg ∞ = 1 := by simp [ENNReal.oneSubExpNeg]

/-- `1 - e^{-x} ≤ 1`. -/
lemma oneSubExpNeg_le_one (x : ℝ≥0∞) : ENNReal.oneSubExpNeg x ≤ 1 := tsub_le_self

/-- The function `x ↦ 1 - e^{-x}` is nondecreasing. -/
lemma oneSubExpNeg_mono : Monotone ENNReal.oneSubExpNeg :=
  fun _ _ hxy ↦ tsub_le_tsub_left (expNegENN_antitone hxy) 1

/-- The function `x ↦ 1 - e^{-x}` is measurable. -/
lemma measurable_oneSubExpNeg : Measurable ENNReal.oneSubExpNeg := oneSubExpNeg_mono.measurable

/-- For a nondecreasing sequence `a n`, `1 - e^{-sup a}` is the supremum of the `1 - e^{-a n}`. -/
lemma oneSubExpNeg_iSup {a : ℕ → ℝ≥0∞} (hmono : Monotone a) :
    ENNReal.oneSubExpNeg (⨆ n, a n) = ⨆ n, ENNReal.oneSubExpNeg (a n) := by
  simp only [oneSubExpNeg_eq_expNegENN]
  rw [expNegENN_iSup hmono, ENNReal.sub_iInf]

/-- For finite `x`, `1 - e^{-x} < 1`. -/
lemma oneSubExpNeg_coe_lt_one (x : ℝ≥0) : ENNReal.oneSubExpNeg x < 1 := by
  rw [oneSubExpNeg_eq_ofReal, ENNReal.expNeg_coe, ENNReal.ofReal_lt_one]
  linarith [Real.exp_pos (-(x : ℝ))]

/-- `1 - e^{-x} = 1` exactly when `x = ∞`. -/
lemma oneSubExpNeg_eq_one_iff (x : ℝ≥0∞) : ENNReal.oneSubExpNeg x = 1 ↔ x = ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ oneSubExpNeg_top⟩
  by_contra hx
  lift x to ℝ≥0 using hx
  exact (oneSubExpNeg_coe_lt_one x).ne h

/-! ### Comparison of `1 - e^{-x}` with `x ∧ 1` -/

/-- `1 - e^{-x} ≤ x ∧ 1` for real `x`. -/
lemma one_sub_exp_neg_le_min {x : ℝ} : 1 - Real.exp (-x) ≤ min x 1 :=
  le_min (by linarith [Real.one_sub_le_exp_neg x]) (by linarith [Real.exp_nonneg (-x)])

/-- `x ∧ 1 ≤ 4 (1 - e^{-x})` for real `x ≥ 0`. -/
lemma min_le_four_mul_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) : min x 1 ≤ 4 * (1 - Real.exp (-x)) := by
  by_cases h : x ≤ 1 / 2
  · have hle := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -x) (abs_le.2 ⟨by linarith, by linarith⟩))).2
    simp only [neg_sq] at hle
    have hmin : min x 1 ≤ x := min_le_left _ _
    nlinarith [sq_nonneg x]
  · have hle := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(1 / 2 : ℝ)) (by norm_num))).2
    have hmono : Real.exp (-x) ≤ Real.exp (-(1 / 2 : ℝ)) := Real.exp_le_exp.2 (by linarith)
    have hmin : min x 1 ≤ 1 := min_le_right _ _
    norm_num at hle
    linarith

/-- `1 - e^{-x} ≤ x ∧ 1` for `x ∈ [0, ∞]`. -/
lemma oneSubExpNeg_le_min_self (x : ℝ≥0∞) : ENNReal.oneSubExpNeg x ≤ min x 1 := by
  refine le_min ?_ (oneSubExpNeg_le_one x)
  by_cases hx : x = ∞
  · simp [hx]
  · lift x to ℝ≥0 using hx
    rw [oneSubExpNeg_eq_ofReal, ENNReal.expNeg_coe, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (one_sub_exp_neg_le_min.trans (min_le_left _ _))

/-- `1 - e^{-x} ≤ x` for `x ∈ [0, ∞]`. -/
lemma oneSubExpNeg_le_self (x : ℝ≥0∞) : ENNReal.oneSubExpNeg x ≤ x :=
  (oneSubExpNeg_le_min_self x).trans (min_le_left _ _)

/-- The lower bound `min x 1 ≤ 2 (1 - e^{-x})` on `[0, ∞]`. -/
lemma min_le_two_mul_oneSubExpNeg (x : ℝ≥0∞) : min x 1 ≤ 2 * ENNReal.oneSubExpNeg x := by
  have key (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : r ≤ 2 * (1 - Real.exp (-r)) := by
    have h : (r + 1) * Real.exp (-r) ≤ 1 := by
      calc
        _ ≤ Real.exp r * Real.exp (-r) := by gcongr; exact Real.add_one_le_exp r
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-r)]
  have hy : min x 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h1 : (min x 1).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right x 1)
  calc
    min x 1 = ENNReal.ofReal (min x 1).toReal := (ENNReal.ofReal_toReal hy).symm
    _ ≤ ENNReal.ofReal (2 * (1 - Real.exp (-(min x 1).toReal))) :=
      ENNReal.ofReal_le_ofReal (key _ ENNReal.toReal_nonneg h1)
    _ = 2 * ENNReal.oneSubExpNeg (min x 1) := by
      rw [ENNReal.ofReal_mul (by norm_num), ← oneSubExpNeg_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy]
      norm_num
    _ ≤ 2 * ENNReal.oneSubExpNeg x := by
      gcongr
      exact oneSubExpNeg_mono (min_le_left _ _)

end Kallenberg.Internal.PointProcesses
