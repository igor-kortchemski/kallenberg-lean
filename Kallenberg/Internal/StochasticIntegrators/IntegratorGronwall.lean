/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.GronwallInequality

/-! # A Gronwall comparison for a linear integral equation

If `W` solves `W(t) + ∫_{(0,t]} g(s) W(s) ds = 1` with `0 ≤ g ≤ 1` and `U` solves the same equation
up to an error `δ`, then `|U - W| ≤ δ e^T` at time `T`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-- A measurable function with values in `[-1, 1]` is integrable over `(0, t]`. -/
private lemma integrable_restrict_Ioc_of_abs_le_one {h : ℝ≥0 → ℝ} (hh : Measurable h) (hb : ∀ s, |h s| ≤ 1)
    (t : ℝ≥0) : Integrable h (lebesgueNNReal.restrict (Set.Ioc 0 t)) := by
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 (by simp [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc])
  exact Integrable.of_bound hh.aestronglyMeasurable 1 (ae_of_all _ hb)

/-- Gronwall comparison of an approximate and an exact solution of the equation
`U(t) + ∫_{(0,t]} g(s) U(s) ds = 1`, for functions `g`, `U`, `W` with values in `[0, 1]`. -/
lemma abs_sub_le_mul_exp_of_integral_equation {g U W : ℝ≥0 → ℝ} (hg : Measurable g) (hU : Measurable U)
    (hW : Measurable W) (hg01 : ∀ t, g t ∈ Set.Icc 0 1) (hU01 : ∀ t, U t ∈ Set.Icc 0 1)
    (hW01 : ∀ t, W t ∈ Set.Icc 0 1) {T : ℝ≥0} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU_eq : ∀ t ≤ T, |U t + ∫ s in Set.Ioc 0 t, g s * U s ∂lebesgueNNReal - 1| ≤ δ)
    (hW_eq : ∀ t ≤ T, W t + ∫ s in Set.Ioc 0 t, g s * W s ∂lebesgueNNReal = 1) :
    |U T - W T| ≤ δ * Real.exp T := by
  have hUW (t : ℝ≥0) : |W t - U t| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hU01 t).2, (hW01 t).1], by linarith [(hU01 t).1, (hW01 t).2]⟩
  have hint {V : ℝ≥0 → ℝ} (hV : Measurable V) (hV01 : ∀ t, V t ∈ Set.Icc 0 1) (t : ℝ≥0) :
      Integrable (fun s => g s * V s) (lebesgueNNReal.restrict (Set.Ioc 0 t)) := by
    refine integrable_restrict_Ioc_of_abs_le_one (hg.mul hV) (fun s => ?_) t
    change |g s * V s| ≤ 1
    rw [abs_of_nonneg (mul_nonneg (hg01 s).1 (hV01 s).1)]
    exact (mul_le_of_le_one_left (hV01 s).1 (hg01 s).2).trans (hV01 s).2
  let H : ℝ≥0 → ℝ≥0∞ := fun t => ⨆ s : {s : ℝ≥0 // s ≤ t}, ENNReal.ofReal |W s.1 - U s.1|
  have hle_H (t : ℝ≥0) : ENNReal.ofReal |W t - U t| ≤ H t :=
    le_iSup (fun s : {s : ℝ≥0 // s ≤ t} => ENNReal.ofReal |W s.1 - U s.1|) ⟨t, le_rfl⟩
  have hH_mono : Monotone H := fun a b hab => iSup_le fun s =>
    le_iSup (fun s : {s : ℝ≥0 // s ≤ b} => ENNReal.ofReal |W s.1 - U s.1|) ⟨s.1, s.2.trans hab⟩
  have hH_fin : H T < ∞ :=
    lt_of_le_of_lt (iSup_le fun s => ENNReal.ofReal_le_one.2 (hUW s.1)) ENNReal.one_lt_top
  have hstep (t : ℝ≥0) (htT : t ≤ T) :
      H t ≤ ENNReal.ofReal δ + ∫⁻ r in Set.Ioc 0 t, H r ∂lebesgueNNReal := by
    refine iSup_le fun ⟨s, hst⟩ => ?_
    have hdiff : W s - U s = -(U s + ∫ r in Set.Ioc 0 s, g r * U r ∂lebesgueNNReal - 1) +
        ∫ r in Set.Ioc 0 s, g r * (U r - W r) ∂lebesgueNNReal := by
      simp only [mul_sub]
      rw [integral_sub (hint hU hU01 s) (hint hW hW01 s)]
      linarith [hW_eq s (hst.trans htT)]
    have hI : ENNReal.ofReal |∫ r in Set.Ioc 0 s, g r * (U r - W r) ∂lebesgueNNReal| ≤
        ∫⁻ r in Set.Ioc 0 t, H r ∂lebesgueNNReal := by
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun r => ?_).trans
        (lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)))
      refine le_trans ?_ (hle_H r)
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hg01 r).1, abs_sub_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (hg01 r).2)
    calc ENNReal.ofReal |W s - U s|
        ≤ ENNReal.ofReal (δ + |∫ r in Set.Ioc 0 s, g r * (U r - W r) ∂lebesgueNNReal|) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hdiff]
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_neg]
          exact hU_eq s (hst.trans htT)
      _ = ENNReal.ofReal δ + ENNReal.ofReal |∫ r in Set.Ioc 0 s, g r * (U r - W r) ∂lebesgueNNReal| :=
          ENNReal.ofReal_add hδ (abs_nonneg _)
      _ ≤ ENNReal.ofReal δ + ∫⁻ r in Set.Ioc 0 t, H r ∂lebesgueNNReal := add_le_add le_rfl hI
  have hgron := Kallenberg.Internal.StochasticEquations.lintegral_gronwall hH_mono hH_fin
    ENNReal.ofReal_ne_top ENNReal.one_ne_top fun t htT => by simpa only [one_mul] using hstep t htT
  have hfin := (hle_H T).trans hgron
  rw [ENNReal.toReal_one, one_mul, ← ENNReal.ofReal_mul hδ,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ (Real.exp_pos _).le)] at hfin
  rwa [abs_sub_comm]

end Kallenberg.Internal.StochasticIntegrators
