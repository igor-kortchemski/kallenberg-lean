/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationExponentialMoments
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Auxiliary results: Continuous and measurable test functions

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.EmpiricalDistributions`.

* `iSup_boundedContinuousFunction_eq_iSup_measurable`: [kallenberg2021], Lemma 24.16 (i), the
  supremum over bounded continuous functions equals the supremum over bounded measurable functions.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The exponential function is Lipschitz with constant `exp C` on `[-C, C]`. -/
private lemma abs_exp_sub_exp_le_exp_mul_abs_sub {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |Real.exp a - Real.exp b| ≤ Real.exp C * |a - b| := by
  have h_exp_le {x y : ℝ} (hxy : y ≤ x) (hx : |x| ≤ C) :
      Real.exp x - Real.exp y ≤ Real.exp C * (x - y) := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y - x)) (Real.exp_pos x).le
    have hrhs : Real.exp (y - x) * Real.exp x = Real.exp y := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : (y - x) * Real.exp x + Real.exp x ≤ Real.exp y := by
      calc (y - x) * Real.exp x + Real.exp x = ((y - x) + 1) * Real.exp x := by ring
        _ ≤ Real.exp (y - x) * Real.exp x := hmul
        _ = Real.exp y := hrhs
    have h2 : Real.exp x - Real.exp y ≤ (x - y) * Real.exp x := by linarith
    have h3 : Real.exp x ≤ Real.exp C := Real.exp_le_exp.mpr (abs_le.mp hx).2
    calc Real.exp x - Real.exp y
        ≤ (x - y) * Real.exp x := h2
      _ ≤ (x - y) * Real.exp C := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = Real.exp C * (x - y) := by ring
  rcases le_total b a with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    exact h_exp_le hab ha
  · rw [abs_sub_comm (Real.exp a) (Real.exp b),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))]
    have habs : |a - b| = b - a := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)]
    rw [habs]
    exact h_exp_le hba hb

/-- Clamping to `[-C, C]` fixes points of the interval and does not increase the distance to them.
-/
private lemma abs_clamp_sub_le {a b C : ℝ} (ha : |a| ≤ C) (hC : 0 ≤ C) :
    |max (-C) (min b C) - a| ≤ |b - a| := by
  have ha' := abs_le.mp ha
  rcases le_total b (-C) with hb | hb
  · have hmin : min b C = b := min_eq_left (hb.trans (by linarith))
    have hmax : max (-C) (min b C) = -C := by rw [hmin]; exact max_eq_left hb
    rw [hmax, abs_sub_comm (-C) a, abs_sub_comm b a,
      abs_of_nonneg (by linarith : 0 ≤ a - -C), abs_of_nonneg (by linarith : 0 ≤ a - b)]
    linarith
  · rcases le_total C b with hb2 | hb2
    · have hmin : min b C = C := min_eq_right hb2
      have hmax : max (-C) (min b C) = C := by rw [hmin]; exact max_eq_right (by linarith)
      rw [hmax, abs_of_nonneg (by linarith : 0 ≤ C - a),
        abs_of_nonneg (by linarith : 0 ≤ b - a)]
      linarith
    · have hmin : min b C = b := min_eq_left hb2
      have hmax : max (-C) (min b C) = b := by rw [hmin]; exact max_eq_right hb
      rw [hmax]

/-- [kallenberg2021], Lemma 24.16 (i) (Donsker, Varadhan): for probability measures on a metrizable
space, the supremum of `ν f - log μ(exp f)` over the bounded continuous functions `f` is equal to
the supremum over the bounded measurable functions. -/
theorem iSup_boundedContinuousFunction_eq_iSup_measurable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetrizableSpace S] (μ ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ⨆ f : S →ᵇ ℝ, ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f =
      ⨆ (f : S → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ s, |f s| ≤ C), ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f => ?_
    refine le_iSup_of_le (f : S → ℝ) ?_
    refine le_iSup_of_le f.continuous.measurable ?_
    refine le_iSup_of_le ⟨‖f‖, fun s => ?_⟩ le_rfl
    simpa using f.norm_coe_le_norm s
  · refine iSup_le fun f => ?_
    refine iSup_le fun hf => ?_
    refine iSup_le fun hbound => ?_
    rcases hbound with ⟨C₀, hC₀⟩
    let C : ℝ := max C₀ 0
    have hC : ∀ s, |f s| ≤ C := fun s => (hC₀ s).trans (le_max_left _ _)
    have hC_nonneg : 0 ≤ C := le_max_right _ _
    have hint_f_add : Integrable f (μ + ν) := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    have hint_fμ : Integrable f μ := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    have hint_fν : Integrable f ν := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
    have h_exists : ∀ n : ℕ, ∃ g : S →ᵇ ℝ,
        (∫ x, ‖f x - g x‖ ∂(μ + ν)) ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨g, hg, _⟩ := hint_f_add.exists_boundedContinuous_integral_sub_le hε
      exact ⟨g, hg⟩
    choose g hg using h_exists
    let h : ℕ → S →ᵇ ℝ := fun n =>
      BoundedContinuousFunction.const S (-C) ⊔ (g n ⊓ BoundedContinuousFunction.const S C)
    have hh_coe (n : ℕ) (s : S) : (h n s : ℝ) = max (-C) (min (g n s) C) := by
      simp [h]
    have hh_bound (n : ℕ) (s : S) : |h n s| ≤ C := by
      rw [hh_coe n s, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have hh_clamp (n : ℕ) (s : S) : |h n s - f s| ≤ |g n s - f s| := by
      rw [hh_coe n s]
      exact abs_clamp_sub_le (hC s) hC_nonneg
    have hint_h_add (n : ℕ) : Integrable (fun s => h n s) (μ + ν) :=
      .of_bound (h n).continuous.measurable.aestronglyMeasurable C (ae_of_all _ (hh_bound n))
    have hint_hμ (n : ℕ) : Integrable (fun s => h n s) μ :=
      .of_bound (h n).continuous.measurable.aestronglyMeasurable C (ae_of_all _ (hh_bound n))
    have hint_hν (n : ℕ) : Integrable (fun s => h n s) ν :=
      .of_bound (h n).continuous.measurable.aestronglyMeasurable C (ae_of_all _ (hh_bound n))
    have hint_g_add (n : ℕ) : Integrable (fun s => g n s) (μ + ν) :=
      .of_bound (g n).continuous.measurable.aestronglyMeasurable _ (ae_of_all _ (g n).norm_coe_le_norm)
    have hint_diff_norm_add (n : ℕ) : Integrable (fun s => ‖h n s - f s‖) (μ + ν) :=
      ((hint_h_add n).sub hint_f_add).norm
    have hint_diff_normμ (n : ℕ) : Integrable (fun s => ‖h n s - f s‖) μ :=
      ((hint_hμ n).sub hint_fμ).norm
    have hint_g_diff_norm_add (n : ℕ) : Integrable (fun s => ‖g n s - f s‖) (μ + ν) :=
      ((hint_g_add n).sub hint_f_add).norm
    have hlin_bound (m : Measure S) (hm : m ≤ μ + ν) (n : ℕ) :
        (∫ s, ‖h n s - f s‖ ∂m) ≤ 1 / ((n : ℝ) + 1) := by
      calc
        (∫ s, ‖h n s - f s‖ ∂m)
            ≤ (∫ s, ‖h n s - f s‖ ∂(μ + ν)) :=
                integral_mono_measure hm (ae_of_all _ fun s => norm_nonneg _) (hint_diff_norm_add n)
        _ ≤ (∫ s, ‖g n s - f s‖ ∂(μ + ν)) := by
                refine integral_mono (hint_diff_norm_add n) (hint_g_diff_norm_add n) (fun s => ?_)
                simpa using hh_clamp n s
        _ = (∫ s, ‖f s - g n s‖ ∂(μ + ν)) := by
                congr 1
                ext s
                exact norm_sub_rev (g n s) (f s)
        _ ≤ 1 / ((n : ℝ) + 1) := hg n
    have h_tendsto_ν : Tendsto (fun n : ℕ => ∫ s, h n s ∂ν) atTop (𝓝 (∫ s, f s ∂ν)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      calc
        ‖(∫ s, h n s ∂ν) - (∫ s, f s ∂ν)‖
            = ‖∫ s, (h n s - f s) ∂ν‖ := by rw [← integral_sub (hint_hν n) hint_fν]
        _ ≤ ∫ s, ‖h n s - f s‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ 1 / ((n : ℝ) + 1) := hlin_bound ν (Measure.le_add_left (le_rfl : ν ≤ ν)) n
    have hint_exphμ (n : ℕ) : Integrable (fun s => Real.exp (h n s)) μ :=
      integrable_exp_of_abs_le (h n).continuous.measurable (hh_bound n)
    have hint_expfμ : Integrable (fun s => Real.exp (f s)) μ := integrable_exp_of_abs_le hf hC
    have hexp_bound (n : ℕ) :
        ‖(∫ s, Real.exp (h n s) ∂μ) - (∫ s, Real.exp (f s) ∂μ)‖ ≤
          Real.exp C * (1 / ((n : ℝ) + 1)) := by
      calc
        ‖(∫ s, Real.exp (h n s) ∂μ) - (∫ s, Real.exp (f s) ∂μ)‖
            = ‖∫ s, (Real.exp (h n s) - Real.exp (f s)) ∂μ‖ := by
                rw [← integral_sub (hint_exphμ n) hint_expfμ]
        _ ≤ ∫ s, ‖Real.exp (h n s) - Real.exp (f s)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ s, |Real.exp (h n s) - Real.exp (f s)| ∂μ := by simp
        _ ≤ ∫ s, Real.exp C * |h n s - f s| ∂μ := by
              refine integral_mono ?_ ?_
                (fun s => abs_exp_sub_exp_le_exp_mul_abs_sub (hh_bound n s) (hC s))
              · simpa using ((hint_exphμ n).sub hint_expfμ).norm
              · simpa using ((hint_diff_normμ n).const_mul (Real.exp C))
        _ = Real.exp C * (∫ s, |h n s - f s| ∂μ) := by rw [integral_const_mul]
        _ ≤ Real.exp C * (1 / ((n : ℝ) + 1)) := by
              gcongr
              simpa using hlin_bound μ (Measure.le_add_right (le_rfl : μ ≤ μ)) n
    have h_tendsto_exp : Tendsto (fun n : ℕ => ∫ s, Real.exp (h n s) ∂μ) atTop
        (𝓝 (∫ s, Real.exp (f s) ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) hexp_bound ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.exp C)
    have hr_pos_f : 0 < ∫ s, Real.exp (f s) ∂μ := integral_exp_pos hint_expfμ
    have h_log_tendsto : Tendsto (fun n : ℕ => Real.log (∫ s, Real.exp (h n s) ∂μ)) atTop
        (𝓝 (Real.log (∫ s, Real.exp (f s) ∂μ))) :=
      (Real.continuousAt_log hr_pos_f.ne').tendsto.comp h_tendsto_exp
    have h_run_tendsto : Tendsto (fun n : ℕ =>
        (∫ s, h n s ∂ν) - Real.log (∫ s, Real.exp (h n s) ∂μ)) atTop
        (𝓝 ((∫ s, f s ∂ν) - Real.log (∫ s, Real.exp (f s) ∂μ))) :=
      h_tendsto_ν.sub h_log_tendsto
    have hterm_le (n : ℕ) :
        (((∫ s, h n s ∂ν) - Real.log (∫ s, Real.exp (h n s) ∂μ) : ℝ) : EReal) ≤
          ⨆ f : S →ᵇ ℝ, ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f := by
      have hΛ : cumulantFunctional μ (h n : S → ℝ) =
          ((Real.log (∫ s, Real.exp (h n s) ∂μ) : ℝ) : EReal) :=
        cumulantFunctional_eq_log_integral_exp μ (h n).continuous.measurable ⟨C, hh_bound n⟩
      rw [EReal.coe_sub, ← hΛ]
      exact le_iSup (fun q : S →ᵇ ℝ => ((∫ s, q s ∂ν : ℝ) : EReal) - cumulantFunctional μ q) (h n)
    have hlim_tendsto : Tendsto (fun n : ℕ =>
        (((∫ s, h n s ∂ν) - Real.log (∫ s, Real.exp (h n s) ∂μ) : ℝ) : EReal)) atTop
        (𝓝 (((∫ s, f s ∂ν) - Real.log (∫ s, Real.exp (f s) ∂μ) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp h_run_tendsto
    have hle : (((∫ s, f s ∂ν) - Real.log (∫ s, Real.exp (f s) ∂μ) : ℝ) : EReal) ≤
        ⨆ f : S →ᵇ ℝ, ((∫ s, f s ∂ν : ℝ) : EReal) - cumulantFunctional μ f :=
      le_of_tendsto' hlim_tendsto hterm_le
    have hΛf : cumulantFunctional μ f = ((Real.log (∫ s, Real.exp (f s) ∂μ) : ℝ) : EReal) :=
      cumulantFunctional_eq_log_integral_exp μ hf ⟨C₀, hC₀⟩
    rw [hΛf, ← EReal.coe_sub]
    exact hle

end Kallenberg.Internal.LargeDeviations
