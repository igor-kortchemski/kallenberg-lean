/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Auxiliary results: Convex bound for dependent spacings

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

private lemma integral_exp_neg_sum_le_exp_add_iSup_of_measurable
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {η : Fin n → Ω → ℝ} (hη : ∀ k, Measurable (η k)) (hη0 : ∀ k, 0 ≤ᵐ[P] η k) (c : ℝ) :
    ∫ ω, Real.exp (-∑ k, η k ω) ∂P ≤ Real.exp (-(n * c)) + ⨆ k, P.real {ω | η k ω < c} := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp [integral_const, probReal_univ]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let w : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
    let A : Fin n → Set Ω := fun k => {ω | η k ω < c}
    have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
      measurableSet_lt (hη k) measurable_const
    have h_nonneg_all : ∀ᵐ ω ∂P, ∀ k, 0 ≤ η k ω := eventually_all.mpr hη0
    have hw1 : ∑ k : Fin n, w k = 1 := by
      calc
        ∑ k : Fin n, w k = (Finset.univ : Finset (Fin n)).card • (n : ℝ)⁻¹ := by
          simp [w]
        _ = (n : ℝ) * (n : ℝ)⁻¹ := by
          rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hnR)
    let g : Ω → ℝ := fun ω =>
      ∑ k : Fin n, w k * (Real.exp (-((n : ℝ) * c)) + (A k).indicator (1 : Ω → ℝ) ω)
    have h_ind_nonneg : ∀ k ω, 0 ≤ (A k).indicator (1 : Ω → ℝ) ω := by
      intro k ω
      by_cases h : ω ∈ A k <;> simp [h]
    have h_ind_le_one : ∀ k ω, (A k).indicator (1 : Ω → ℝ) ω ≤ 1 := by
      intro k ω
      by_cases h : ω ∈ A k <;> simp [h]
    have h_jensen : ∀ᵐ ω ∂P, Real.exp (-∑ k, η k ω) ≤ g ω := by
      filter_upwards [h_nonneg_all] with ω hω
      have hj := ConvexOn.map_sum_le convexOn_exp (t := Finset.univ) (w := w)
        (p := fun k : Fin n => -((n : ℝ) * η k ω)) (s := Set.univ)
        (by intro k _; exact le_of_lt (inv_pos.mpr hnR)) hw1 (by intro k _; trivial)
      have hsum : ∑ k : Fin n, w k • (-((n : ℝ) * η k ω)) = -∑ k : Fin n, η k ω := by
        have hterm : ∀ k : Fin n, w k • (-((n : ℝ) * η k ω)) = -η k ω := by
          intro k
          simp only [w, smul_eq_mul]
          field_simp [ne_of_gt hnR]
        simp_rw [hterm]
        simp
      rw [hsum] at hj
      have hstep : ∑ k : Fin n, w k • Real.exp (-((n : ℝ) * η k ω)) ≤ g ω := by
        apply Finset.sum_le_sum
        intro k _
        simp only [smul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hnR))
        by_cases hkc : η k ω < c
        · have hmem : ω ∈ A k := hkc
          simp only [Set.indicator_of_mem hmem, Pi.one_apply]
          have hexp : Real.exp (-((n : ℝ) * η k ω)) ≤ 1 := by
            rw [← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            nlinarith [hnR, hω k]
          linarith [Real.exp_pos (-((n : ℝ) * c))]
        · have hnotmem : ω ∉ A k := hkc
          rw [Set.indicator_of_notMem hnotmem, add_zero]
          apply Real.exp_le_exp.mpr
          nlinarith [hnR, le_of_not_gt hkc]
      exact hj.trans hstep
    have h_left_meas : Measurable (fun ω => Real.exp (-∑ k, η k ω)) := by
      apply Real.measurable_exp.comp
      apply Measurable.neg
      exact Finset.measurable_sum _ (fun k _ => hη k)
    have h_left_int : Integrable (fun ω => Real.exp (-∑ k, η k ω)) P := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) h_left_meas.aestronglyMeasurable ?_
      filter_upwards [h_nonneg_all] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hsum_nonneg : 0 ≤ ∑ k : Fin n, η k ω := Finset.sum_nonneg fun k _ => hω k
      linarith
    have hg_meas : Measurable g := by
      apply Finset.measurable_sum
      intro k _
      apply measurable_const.mul
      exact measurable_const.add (measurable_const.indicator (hA_meas k))
    have hg_nonneg : ∀ ω, 0 ≤ g ω := by
      intro ω
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (le_of_lt (inv_pos.mpr hnR))
        (add_nonneg (Real.exp_pos _).le (h_ind_nonneg k ω))
    have hg_le : ∀ ω, g ω ≤ Real.exp (-((n : ℝ) * c)) + 1 := by
      intro ω
      calc
        g ω ≤ ∑ k : Fin n, w k * (Real.exp (-((n : ℝ) * c)) + 1) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hnR))
          linarith [h_ind_le_one k ω]
        _ = Real.exp (-((n : ℝ) * c)) + 1 := by
          simp only [w]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (ne_of_gt hnR), one_mul]
    have h_g_int : Integrable g P := by
      refine Integrable.mono' (integrable_const (Real.exp (-((n : ℝ) * c)) + 1))
        hg_meas.aestronglyMeasurable ?_
      apply Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg ω)]
      exact hg_le ω
    have h_main : ∫ ω, Real.exp (-∑ k, η k ω) ∂P ≤ ∫ ω, g ω ∂P :=
      integral_mono_ae h_left_int h_g_int h_jensen
    have hterm_int : ∀ k : Fin n,
        Integrable (fun ω => w k * (Real.exp (-((n : ℝ) * c)) + (A k).indicator (1 : Ω → ℝ) ω)) P := by
      intro k
      have hm : Measurable (fun ω => w k * (Real.exp (-((n : ℝ) * c)) + (A k).indicator (1 : Ω → ℝ) ω)) :=
        measurable_const.mul (measurable_const.add (measurable_const.indicator (hA_meas k)))
      refine Integrable.mono' (integrable_const (w k * (Real.exp (-((n : ℝ) * c)) + 1)))
        hm.aestronglyMeasurable ?_
      apply Eventually.of_forall
      intro ω
      have hw : 0 ≤ w k := le_of_lt (inv_pos.mpr hnR)
      have h0 : 0 ≤ w k * (Real.exp (-((n : ℝ) * c)) + (A k).indicator (1 : Ω → ℝ) ω) :=
        mul_nonneg hw (add_nonneg (Real.exp_pos _).le (h_ind_nonneg k ω))
      have h1 : w k * (Real.exp (-((n : ℝ) * c)) + (A k).indicator (1 : Ω → ℝ) ω) ≤
          w k * (Real.exp (-((n : ℝ) * c)) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [h_ind_le_one k ω]) hw
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    have h_g_integral : ∫ ω, g ω ∂P =
        Real.exp (-((n : ℝ) * c)) + (n : ℝ)⁻¹ * ∑ k : Fin n, P.real (A k) := by
      calc
        ∫ ω, g ω ∂P
            = ∑ k : Fin n,
                ∫ ω, w k * (Real.exp (-((n : ℝ) * c)) + (A k).indicator (1 : Ω → ℝ) ω) ∂P := by
              apply integral_finsetSum
              intro k _
              exact hterm_int k
        _ = ∑ k : Fin n, w k *
              ∫ ω, (Real.exp (-((n : ℝ) * c)) + (A k).indicator (1 : Ω → ℝ) ω) ∂P := by
              apply Finset.sum_congr rfl
              intro k _
              rw [integral_const_mul]
        _ = ∑ k : Fin n, w k * (Real.exp (-((n : ℝ) * c)) + P.real (A k)) := by
              apply Finset.sum_congr rfl
              intro k _
              congr 1
              have h1 : Integrable (fun _ : Ω => Real.exp (-((n : ℝ) * c))) P := integrable_const _
              have h2 : Integrable (fun ω : Ω => (A k).indicator (1 : Ω → ℝ) ω) P :=
                (integrable_const (1 : ℝ)).indicator (hA_meas k)
              rw [integral_add h1 h2, integral_const, integral_indicator_one (hA_meas k)]
              simp [probReal_univ]
        _ = Real.exp (-((n : ℝ) * c)) + (n : ℝ)⁻¹ * ∑ k : Fin n, P.real (A k) := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib]
              congr 1
              · rw [← Finset.sum_mul, hw1, one_mul]
              · simp only [w]
                rw [Finset.mul_sum]
    have hbdd : BddAbove (Set.range fun k : Fin n => P.real (A k)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨k, rfl⟩
      calc
        P.real (A k) ≤ P.real Set.univ := measureReal_mono (Set.subset_univ (A k))
        _ = 1 := probReal_univ
    have h_avg_le : (n : ℝ)⁻¹ * ∑ k : Fin n, P.real (A k) ≤ ⨆ k : Fin n, P.real (A k) := by
      have hsum_le : ∑ k : Fin n, P.real (A k) ≤ (n : ℝ) * ⨆ k : Fin n, P.real (A k) := by
        calc
          ∑ k : Fin n, P.real (A k) ≤ ∑ _k : Fin n, (⨆ k : Fin n, P.real (A k)) := by
            apply Finset.sum_le_sum
            intro k _
            exact le_ciSup hbdd k
          _ = (n : ℝ) * ⨆ k : Fin n, P.real (A k) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (n : ℝ)⁻¹ * ∑ k : Fin n, P.real (A k)
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ⨆ k : Fin n, P.real (A k)) := by
              exact mul_le_mul_of_nonneg_left hsum_le (le_of_lt (inv_pos.mpr hnR))
        _ = ⨆ k : Fin n, P.real (A k) := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hnR), one_mul]
    calc
      ∫ ω, Real.exp (-∑ k, η k ω) ∂P ≤ ∫ ω, g ω ∂P := h_main
      _ = Real.exp (-((n : ℝ) * c)) + (n : ℝ)⁻¹ * ∑ k : Fin n, P.real (A k) := h_g_integral
      _ ≤ Real.exp (-((n : ℝ) * c)) + ⨆ k : Fin n, P.real {ω | η k ω < c} := by
            change Real.exp (-((n : ℝ) * c)) + (n : ℝ)⁻¹ * ∑ k : Fin n, P.real {ω | η k ω < c} ≤
              Real.exp (-((n : ℝ) * c)) + ⨆ k : Fin n, P.real {ω | η k ω < c}
            gcongr

/-- For [kallenberg2021], Lemma 23.13, let `ξ k`, `k < n`, be almost everywhere measurable and
almost surely nonnegative under the probability measure `P`. Then
`E exp (-∑ ξ k) ≤ exp (-n c) + max_k P (ξ k < c)` without any independence assumption. It is not
needed that `c > 0`, since the inequality is immediate for `c ≤ 0`. For `n = 0` the maximum means
`0`. -/
theorem integral_exp_neg_sum_le_exp_add_iSup {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ k, AEMeasurable (ξ k) P) (hξ0 : ∀ k, 0 ≤ᵐ[P] ξ k) (c : ℝ) :
    ∫ ω, Real.exp (-∑ k, ξ k ω) ∂P ≤ Real.exp (-(n * c)) + ⨆ k, P.real {ω | ξ k ω < c} := by
  classical
  by_cases hn : n = 0
  · subst hn
    simp [integral_const, probReal_univ]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    let η : Fin n → Ω → ℝ := fun k => (hξ k).mk (ξ k)
    have hη_meas : ∀ k, Measurable (η k) := fun k => (hξ k).measurable_mk
    have hη_eq : ∀ k, ξ k =ᵐ[P] η k := fun k => (hξ k).ae_eq_mk
    have hη0 : ∀ k, 0 ≤ᵐ[P] η k := by
      intro k
      filter_upwards [hξ0 k, hη_eq k] with ω h0 hEq
      rwa [← hEq]
    have h_int_eq : ∫ ω, Real.exp (-∑ k, ξ k ω) ∂P =
        ∫ ω, Real.exp (-∑ k, η k ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [eventually_all.mpr hη_eq] with ω hEq
      simp only [hEq]
    have h_sup_eq : (⨆ k, P.real {ω | ξ k ω < c}) = ⨆ k, P.real {ω | η k ω < c} := by
      apply iSup_congr
      intro k
      apply measureReal_congr
      filter_upwards [hη_eq k] with ω hEq
      simp [hEq]
    rw [h_int_eq, h_sup_eq]
    exact integral_exp_neg_sum_le_exp_add_iSup_of_measurable hη_meas hη0 c

end Kallenberg.Internal.FunctionalConvergence
