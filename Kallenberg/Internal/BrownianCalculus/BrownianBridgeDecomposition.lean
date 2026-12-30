/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeKernels
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Brownian.GaussianProcesses
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.ConditionalProbability

/-! # Auxiliary results: the semi-martingale decomposition of a Brownian bridge

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Invariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Paths of the bridge and a continuous adapted version -/

private lemma integral_one_div_one_sub {t : ℝ} (ht1 : t < 1) :
    ∫ v in (0 : ℝ)..t, 1 / (1 - v) = -Real.log (1 - t) := by
  have hsub : (∫ v in (0 : ℝ)..t, 1 / (1 - v)) = ∫ u in (1 - t)..1, 1 / u := by
    have h := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ 1 / u) (1 : ℝ) (a := 0) (b := t)
    rw [sub_zero] at h
    exact h
  rw [hsub, integral_one_div_of_pos (by linarith) zero_lt_one]
  rw [one_div, Real.log_inv]

private lemma Klim_eq_indicator_sub_integral {ρ : ℝ} (hρ1 : ρ < 1) {t : ℝ} :
    bridgeKernelLimit ρ t = (if t ≤ ρ then (1 : ℝ) else 0) -
      ∫ v in (0 : ℝ)..min t ρ, 1 / (1 - v) := by
  by_cases ht : t ≤ ρ
  · have ht_lt : t < 1 := lt_of_le_of_lt ht hρ1
    rw [min_eq_left ht, ite_eq_left ht, integral_one_div_one_sub ht_lt]
    unfold bridgeKernelLimit
    rw [ite_eq_left ht]
    ring
  · rw [min_eq_right (le_of_not_ge ht), ite_eq_right ht,
      integral_one_div_one_sub hρ1]
    unfold bridgeKernelLimit
    rw [ite_eq_right ht]
    ring

private lemma abs_KPart_sub_Klim_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ)
    {t : ℝ} (ht0 : 0 ≤ t) :
    |bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t| ≤ 2 * bridgeKernelPartialSumBound ρ N / (1 - ρ) := by
  classical
  set h : ℝ := bridgeKernelPartialSumBound ρ N with hhdef
  have hh : 0 < h := hPart_pos hρ0 N
  set j0 : ℕ := max 1 (Nat.ceil (t / h)) with hj0def
  set m : ℕ := min (j0 - 1) (N + 1) with hmdef
  have hhm : h * (N + 1 : ℝ) = ρ := by
    rw [hhdef]
    unfold bridgeKernelPartialSumBound
    have hne : (N + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hreg : ((N + 1 : ℕ) : ℝ) * h = ρ := by
    rw [← hhm]
    push_cast
    ring
  have hm_le : m ≤ N + 1 := min_le_right _ _
  have hcond (j : ℕ) (hj : j < N + 1) :
      ((j + 1 : ℕ) : ℝ) * h < t ↔ j < m := by
    rw [hmdef]
    have h1 : ((j + 1 : ℕ) : ℝ) * h < t ↔ ((j + 1 : ℕ) : ℝ) < t / h :=
      (lt_div_iff₀ hh).symm
    have h2 : ((j + 1 : ℕ) : ℝ) < t / h ↔ (j + 1 : ℕ) < Nat.ceil (t / h) :=
      Nat.lt_ceil.symm
    rw [h1, h2, hj0def]
    have hjn : (1 : ℕ) ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    omega
  have hmh_le : (m : ℝ) * h ≤ min t ρ := by
    by_cases ht : t ≤ ρ
    · rw [min_eq_left ht]
      have hdiv_le : t / h ≤ ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hh]
        rw [hreg]
        exact ht
      have hc_le : Nat.ceil (t / h) ≤ N + 1 := Nat.ceil_le.mpr hdiv_le
      have hj0_le : j0 ≤ N + 1 := by
        rw [hj0def]
        exact max_le (Nat.succ_le_succ (Nat.zero_le N)) hc_le
      have hm_eq : m = j0 - 1 := by
        rw [hmdef, min_eq_left]
        omega
      rcases le_total (Nat.ceil (t / h)) 1 with hcle | hcgt
      · have hj0_1 : j0 = 1 := by rw [hj0def]; omega
        rw [hm_eq, hj0_1]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
        exact ht0
      · have hj0_eq : j0 = Nat.ceil (t / h) := by rw [hj0def]; omega
        rw [hm_eq, hj0_eq]
        have hlt_div : (((Nat.ceil (t / h) - 1 : ℕ) : ℝ)) < t / h :=
          Nat.lt_ceil.mp (by omega : Nat.ceil (t / h) - 1 < Nat.ceil (t / h))
        exact le_of_lt ((lt_div_iff₀ hh).mp hlt_div)
    · have ht_gt : ρ < t := lt_of_not_ge ht
      rw [min_eq_right (le_of_lt ht_gt)]
      have hc_gt : N + 1 < Nat.ceil (t / h) := by
        rw [Nat.lt_ceil]
        rw [lt_div_iff₀ hh]
        rw [hreg]
        exact ht_gt
      have hj0_ge : N + 2 ≤ j0 := by
        rw [hj0def]
        omega
      have hm_eq : m = N + 1 := by
        rw [hmdef]
        omega
      rw [hm_eq, hreg]
  have hgap_le : min t ρ - (m : ℝ) * h ≤ h := by
    by_cases ht : t ≤ ρ
    · rw [min_eq_left ht]
      have hdiv_le : t / h ≤ ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hh]
        rw [hreg]
        exact ht
      have hc_le : Nat.ceil (t / h) ≤ N + 1 := Nat.ceil_le.mpr hdiv_le
      have hj0_le : j0 ≤ N + 1 := by
        rw [hj0def]
        exact max_le (Nat.succ_le_succ (Nat.zero_le N)) hc_le
      have hm_eq : m = j0 - 1 := by
        rw [hmdef, min_eq_left]
        omega
      rcases le_total (Nat.ceil (t / h)) 1 with hcle | hcgt
      · have hj0_1 : j0 = 1 := by rw [hj0def]; omega
        rw [hm_eq, hj0_1]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
        have hdiv_le1 : t / h ≤ 1 := by
          have := Nat.ceil_le.mp (by omega : Nat.ceil (t / h) ≤ 1)
          simpa using this
        rw [div_le_iff₀ hh] at hdiv_le1
        simpa using hdiv_le1
      · have hj0_eq : j0 = Nat.ceil (t / h) := by rw [hj0def]; omega
        rw [hm_eq, hj0_eq]
        have hle_div : t / h ≤ ((Nat.ceil (t / h) - 1 + 1 : ℕ) : ℝ) := by
          have hsub_one : Nat.ceil (t / h) - 1 + 1 = Nat.ceil (t / h) :=
            Nat.sub_add_cancel (by omega)
          rw [hsub_one]
          exact Nat.le_ceil (t / h)
        have hle_mul : t ≤ ((Nat.ceil (t / h) - 1 + 1 : ℕ) : ℝ) * h :=
          (div_le_iff₀ hh).mp hle_div
        have hcast : (((Nat.ceil (t / h) - 1 : ℕ) : ℝ) * h) + h =
            ((Nat.ceil (t / h) - 1 + 1 : ℕ) : ℝ) * h := by
          push_cast
          ring
        linarith
    · have ht_gt : ρ < t := lt_of_not_ge ht
      rw [min_eq_right (le_of_lt ht_gt)]
      have hc_gt : N + 1 < Nat.ceil (t / h) := by
        rw [Nat.lt_ceil]
        rw [lt_div_iff₀ hh]
        rw [hreg]
        exact ht_gt
      have hj0_ge : N + 2 ≤ j0 := by
        rw [hj0def]
        omega
      have hm_eq : m = N + 1 := by
        rw [hmdef]
        omega
      rw [hm_eq, hreg, sub_self]
      exact hh.le
  have hsum_eq : (∑ i : Fin (N + 1),
      (if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0)) =
      ∑ j ∈ Finset.range m, 1 / (1 - ((j + 1 : ℕ) : ℝ) * h) := by
    have hvpart : ∀ i : Fin (N + 1), vPart ρ N i = (((i : ℕ) + 1 : ℕ) : ℝ) * h := by
      intro i
      rw [vPart, ← hhdef]
      congr 1
      push_cast
      ring
    simp_rw [hvpart]
    rw [fin_sum_offset_R (fun j : ℕ ↦
      if (j : ℝ) * h < t then 1 / (1 - (j : ℝ) * h) else 0) (N + 1)]
    rw [sum_Icc_one_eq_sum_range_real
      (fun j : ℕ ↦ if (j : ℝ) * h < t then 1 / (1 - (j : ℝ) * h) else 0) (N + 1)]
    have h1 : (∑ j ∈ Finset.range (N + 1),
        (if (((j + 1 : ℕ) : ℝ) * h < t) then
          1 / (1 - (((j + 1 : ℕ) : ℝ) * h)) else 0)) =
          ∑ j ∈ Finset.range (N + 1),
        (if j < m then 1 / (1 - ((j + 1 : ℕ) : ℝ) * h) else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      by_cases hjm : j < m
      · have hP : (((j + 1 : ℕ) : ℝ) * h < t) := (hcond j hj).mpr hjm
        rw [ite_eq_left hP, ite_eq_left hjm]
      · have hP : ¬ (((j + 1 : ℕ) : ℝ) * h < t) := by
          intro h
          exact hjm ((hcond j hj).mp h)
        rw [ite_eq_right hP, ite_eq_right hjm]
    rw [h1]
    have hsub : Finset.range m ⊆ Finset.range (N + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    rw [← Finset.sum_subset hsub ?_]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_left (by omega : j < m)]
    · intro j hj hjnot
      rw [Finset.mem_range] at hj hjnot
      have hge : ¬ j < m := by omega
      rw [ite_eq_right hge]
  have hKPart := KPart_eq_indicator_sub_sum hρ0 hρ1 N t
  have hKlim := Klim_eq_indicator_sub_integral hρ1 (t := t)
  set S : ℝ := ∑ j ∈ Finset.range m, 1 / (1 - ((j + 1 : ℕ) : ℝ) * h) with hSdef
  set J : ℝ := ∫ v in (0 : ℝ)..min t ρ, 1 / (1 - v) with hJdef
  have hInt1 : IntervalIntegrable (fun v : ℝ ↦ 1 / (1 - v)) volume 0 ((m : ℝ) * h) :=
    intervalIntegrable_inv_one_sub (by positivity) (hmh_le.trans (min_le_right _ _)) hρ1
  have hInt2 : IntervalIntegrable (fun v : ℝ ↦ 1 / (1 - v)) volume ((m : ℝ) * h) (min t ρ) :=
    intervalIntegrable_inv_one_sub hmh_le (min_le_right _ _) hρ1
  have hsplit : J = (∫ v in (0 : ℝ)..((m : ℝ) * h), 1 / (1 - v)) +
      ∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v) :=
    (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
  have hdiff : (if t ≤ ρ then (1 : ℝ) else 0) - h * S -
      ((if t ≤ ρ then (1 : ℝ) else 0) - J) =
      (∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v)) -
        (h * S - ∫ v in (0 : ℝ)..((m : ℝ) * h), 1 / (1 - v)) := by
    rw [hsplit]
    ring
  rw [hKPart, hKlim, hsum_eq, ← hhdef]
  change |(if t ≤ ρ then (1 : ℝ) else 0) - h * S -
      ((if t ≤ ρ then (1 : ℝ) else 0) - J)| ≤ 2 * h / (1 - ρ)
  rw [hdiff]
  have hA_le : |h * S - ∫ v in (0 : ℝ)..((m : ℝ) * h), 1 / (1 - v)| ≤ h / (1 - ρ) := by
    refine (abs_riemann_sum_range_inv_one_sub_le hρ0.le hρ1 hh
      (hmh_le.trans (min_le_right _ _))).trans ?_
    have hle : 1 / (1 - ρ) - 1 ≤ (1 - ρ)⁻¹ := by
      rw [one_div]
      linarith
    exact mul_le_mul_of_nonneg_left hle hh.le
  have hB_nonneg : 0 ≤ ∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v) := by
    refine intervalIntegral.integral_nonneg hmh_le fun x hx => ?_
    have hxρ : x ≤ ρ := hx.2.trans (min_le_right _ _)
    exact one_div_nonneg.mpr (by linarith)
  have hB_le : ∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v) ≤ h / (1 - ρ) := by
    have hpos : 0 < 1 - ρ := by linarith
    have hmono_b : (∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v)) ≤
        ∫ _ in ((m : ℝ) * h)..min t ρ, (1 / (1 - ρ)) := by
      refine intervalIntegral.integral_mono_on hmh_le hInt2 intervalIntegrable_const fun x hx => ?_
      have hxρ : x ≤ ρ := hx.2.trans (min_le_right _ _)
      exact one_div_le_one_div_of_le hpos (by linarith)
    have hconst : (∫ _ in ((m : ℝ) * h)..min t ρ, (1 / (1 - ρ))) =
        (min t ρ - (m : ℝ) * h) * (1 / (1 - ρ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst] at hmono_b
    calc (∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v))
        ≤ (min t ρ - (m : ℝ) * h) * (1 / (1 - ρ)) := hmono_b
      _ ≤ h * (1 / (1 - ρ)) := by gcongr
      _ = h / (1 - ρ) := by ring
  have hB_abs : |∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v)| ≤ h / (1 - ρ) := by
    rw [abs_of_nonneg hB_nonneg]
    exact hB_le
  calc |(∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v)) -
        (h * S - ∫ v in (0 : ℝ)..((m : ℝ) * h), 1 / (1 - v))|
      ≤ |∫ v in ((m : ℝ) * h)..min t ρ, 1 / (1 - v)| +
          |h * S - ∫ v in (0 : ℝ)..((m : ℝ) * h), 1 / (1 - v)| := abs_sub _ _
    _ ≤ h / (1 - ρ) + h / (1 - ρ) := add_le_add hB_abs hA_le
    _ = 2 * h / (1 - ρ) := by ring

private lemma measurable_Klim_sq (ρ : ℝ) : Measurable fun t : ℝ ↦ bridgeKernelLimit ρ t ^ 2 := by
  have h1 : Measurable fun t : ℝ ↦ (if t ≤ ρ then (1 + Real.log (1 - t)) ^ 2 else
      (Real.log (1 - ρ)) ^ 2) := by
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    exact ((measurable_const.add ((Real.measurable_log.comp (measurable_const.sub measurable_id)))).pow_const 2)
  have h2 : (fun t : ℝ ↦ bridgeKernelLimit ρ t ^ 2) =
      fun t ↦ if t ≤ ρ then (1 + Real.log (1 - t)) ^ 2 else (Real.log (1 - ρ)) ^ 2 := by
    funext t
    unfold bridgeKernelLimit
    split_ifs <;> rfl
  rw [h2]
  exact h1

private lemma abs_Klim_le {ρ : ℝ} (hρ1 : ρ < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |bridgeKernelLimit ρ t| ≤ 1 + |Real.log (1 - ρ)| := by
  unfold bridgeKernelLimit
  split_ifs with ht
  · have hge : Real.log (1 - ρ) ≤ Real.log (1 - t) :=
      Real.log_le_log (by linarith) (by linarith)
    have hle : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log (1 - ρ)), le_abs_self (Real.log (1 - ρ)),
      neg_abs_le (Real.log (1 - ρ))]
  · rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log (1 - ρ)), le_abs_self (Real.log (1 - ρ)),
      neg_abs_le (Real.log (1 - ρ))]

private lemma measurable_KPart (ρ : ℝ) (N : ℕ) : Measurable (bridgeKernelPartialSum ρ N) := by
  unfold bridgeKernelPartialSum
  refine Finset.measurable_sum _ fun i _ => ?_
  exact measurable_const.mul (measurable_bridgeKernel _)

private lemma abs_integral_KPart_sq_sub_Klim_sq_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    |(∫ t in (0 : ℝ)..1, bridgeKernelPartialSum ρ N t ^ 2) - ∫ t in (0 : ℝ)..1, bridgeKernelLimit ρ t ^ 2|
      ≤ (2 * bridgeKernelPartialSumBound ρ N / (1 - ρ)) *
        (2 * (1 + |Real.log (1 - ρ)|) + 2 * bridgeKernelPartialSumBound ρ N / (1 - ρ)) := by
  let C : ℝ := 1 + |Real.log (1 - ρ)|
  let δ : ℝ := 2 * bridgeKernelPartialSumBound ρ N / (1 - ρ)
  have hh : 0 < bridgeKernelPartialSumBound ρ N := hPart_pos hρ0 N
  have hδ_nonneg : 0 ≤ δ := by
    have hpos : 0 < 1 - ρ := by linarith
    positivity
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |bridgeKernelPartialSum ρ N t ^ 2 - bridgeKernelLimit ρ t ^ 2| ≤ δ * (2 * C + δ) := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hK : |bridgeKernelLimit ρ t| ≤ C := abs_Klim_le hρ1 ht0 ht1
    have hdiff : |bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t| ≤ δ := abs_KPart_sub_Klim_le hρ0 hρ1 N ht0
    have hKPart_le : |bridgeKernelPartialSum ρ N t| ≤ C + δ := by
      have heq : bridgeKernelPartialSum ρ N t = (bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t) + bridgeKernelLimit ρ t := by ring
      rw [heq]
      calc |(bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t) + bridgeKernelLimit ρ t|
          ≤ |bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t| + |bridgeKernelLimit ρ t| := abs_add_le ..
        _ ≤ δ + C := add_le_add hdiff hK
        _ = C + δ := by ring
    have hsum_le : |bridgeKernelPartialSum ρ N t + bridgeKernelLimit ρ t| ≤ 2 * C + δ := by
      calc |bridgeKernelPartialSum ρ N t + bridgeKernelLimit ρ t|
          ≤ |bridgeKernelPartialSum ρ N t| + |bridgeKernelLimit ρ t| := abs_add_le ..
        _ ≤ (C + δ) + C := add_le_add hKPart_le hK
        _ = 2 * C + δ := by ring
    calc |bridgeKernelPartialSum ρ N t ^ 2 - bridgeKernelLimit ρ t ^ 2|
        = |(bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t) * (bridgeKernelPartialSum ρ N t + bridgeKernelLimit ρ t)| := by
            rw [sq_sub_sq, mul_comm]
      _ = |bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t| * |bridgeKernelPartialSum ρ N t + bridgeKernelLimit ρ t| := abs_mul _ _
      _ ≤ δ * (2 * C + δ) := mul_le_mul hdiff hsum_le (abs_nonneg _) hδ_nonneg
  have hKlim_meas : Measurable fun t : ℝ ↦ bridgeKernelLimit ρ t ^ 2 := measurable_Klim_sq ρ
  have hKlim_int : IntervalIntegrable (fun t : ℝ ↦ bridgeKernelLimit ρ t ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_bounded_measurable
      (C := (1 + |Real.log (1 - ρ)|) ^ 2) hKlim_meas ?_
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hb := abs_Klim_le hρ1 ht.1.le ht.2
    calc |bridgeKernelLimit ρ t ^ 2| = |bridgeKernelLimit ρ t| ^ 2 := by rw [abs_pow]
      _ ≤ (1 + |Real.log (1 - ρ)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hKPart_int : IntervalIntegrable (fun t : ℝ ↦ bridgeKernelPartialSum ρ N t ^ 2) volume 0 1 := by
    refine intervalIntegrable_of_bounded_measurable (C := (C + δ) ^ 2)
      ((measurable_KPart ρ N).pow_const 2) ?_
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hK : |bridgeKernelLimit ρ t| ≤ C := abs_Klim_le hρ1 ht0 ht1
    have hdiff : |bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t| ≤ δ := abs_KPart_sub_Klim_le hρ0 hρ1 N ht0
    have hKPart_le : |bridgeKernelPartialSum ρ N t| ≤ C + δ := by
      have heq : bridgeKernelPartialSum ρ N t = (bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t) + bridgeKernelLimit ρ t := by ring
      rw [heq]
      calc |(bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t) + bridgeKernelLimit ρ t|
          ≤ |bridgeKernelPartialSum ρ N t - bridgeKernelLimit ρ t| + |bridgeKernelLimit ρ t| := abs_add_le ..
        _ ≤ δ + C := add_le_add hdiff hK
        _ = C + δ := by ring
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hKPart_le 2
  have hsub : (∫ t in (0 : ℝ)..1, bridgeKernelPartialSum ρ N t ^ 2) - ∫ t in (0 : ℝ)..1, bridgeKernelLimit ρ t ^ 2 =
      ∫ t in (0 : ℝ)..1, (bridgeKernelPartialSum ρ N t ^ 2 - bridgeKernelLimit ρ t ^ 2) :=
    (intervalIntegral.integral_sub hKPart_int hKlim_int).symm
  have hsub_int : IntervalIntegrable (fun t : ℝ ↦ bridgeKernelPartialSum ρ N t ^ 2 - bridgeKernelLimit ρ t ^ 2) volume 0 1 :=
    hKPart_int.sub hKlim_int
  calc |(∫ t in (0 : ℝ)..1, bridgeKernelPartialSum ρ N t ^ 2) - ∫ t in (0 : ℝ)..1, bridgeKernelLimit ρ t ^ 2|
      = |∫ t in (0 : ℝ)..1, (bridgeKernelPartialSum ρ N t ^ 2 - bridgeKernelLimit ρ t ^ 2)| := by rw [hsub]
    _ ≤ ∫ t in (0 : ℝ)..1, |bridgeKernelPartialSum ρ N t ^ 2 - bridgeKernelLimit ρ t ^ 2| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, δ * (2 * C + δ) :=
        intervalIntegral.integral_mono_on zero_le_one
          hsub_int.abs intervalIntegrable_const hbound
    _ = δ * (2 * C + δ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma tendsto_integral_KPart_sq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, bridgeKernelPartialSum ρ N t ^ 2) atTop (𝓝 ρ) := by
  let C : ℝ := 1 + |Real.log (1 - ρ)|
  let δ : ℕ → ℝ := fun N ↦ 2 * bridgeKernelPartialSumBound ρ N / (1 - ρ)
  have hh0 : Tendsto (fun N : ℕ ↦ bridgeKernelPartialSumBound ρ N) atTop (𝓝 0) := by
    have hden : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h := hden.const_div_atTop ρ
    simpa [bridgeKernelPartialSumBound] using h
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ ↦ 2 * bridgeKernelPartialSumBound ρ N) atTop (𝓝 0) := by
      simpa using hh0.const_mul (2 : ℝ)
    have hdiv := h2.div_const (1 - ρ)
    simpa [δ] using hdiv
  have hprod : Tendsto (fun N : ℕ ↦ δ N * (2 * C + δ N)) atTop (𝓝 0) := by
    have h2C : Tendsto (fun N : ℕ ↦ 2 * C + δ N) atTop (𝓝 (2 * C)) := by
      simpa using (tendsto_const_nhds (x := 2 * C)).add hδ0
    have := hδ0.mul h2C
    simpa using this
  have hKlim_int (N : ℕ) : ∫ t in (0 : ℝ)..1, bridgeKernelLimit ρ t ^ 2 = ρ :=
    integral_Klim_sq hρ0.le hρ1
  have hupper : Tendsto (fun N : ℕ ↦ ρ + δ N * (2 * C + δ N)) atTop (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).add hprod
  have hlower : Tendsto (fun N : ℕ ↦ ρ - δ N * (2 * C + δ N)) atTop (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).sub hprod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hupper ?_ ?_
  · intro N
    have h := abs_integral_KPart_sq_sub_Klim_sq_le hρ0 hρ1 N
    rw [hKlim_int N] at h
    have h1 := (abs_le.mp h).1
    dsimp [δ, C] at h1 ⊢
    linarith
  · intro N
    have h := abs_integral_KPart_sq_sub_Klim_sq_le hρ0 hρ1 N
    rw [hKlim_int N] at h
    have h2 := (abs_le.mp h).2
    dsimp [δ, C] at h2 ⊢
    linarith

private lemma tendsto_uniform_riemannSum_right {f : ℝ → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hf : ContinuousOn f (Set.Icc 0 ρ)) :
    Tendsto (fun N : ℕ ↦ (ρ / (N + 1 : ℝ)) *
      ∑ i : Fin (N + 1), f (((i : ℕ) + 1 : ℝ) * (ρ / (N + 1 : ℝ))))
      atTop (𝓝 (∫ x in (0 : ℝ)..ρ, f x)) := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (ρ + 1) := by positivity
    have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hf
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (ρ + 1)) hε'
    obtain ⟨N0, hN0⟩ := exists_nat_gt (ρ / δ)
    refine ⟨N0, fun N hN => ?_⟩
    set M : ℕ := N + 1 with hMdef
    have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.succ_pos N
    set h : ℝ := ρ / M with hhdef
    have hhpos : 0 < h := div_pos hρpos hMpos
    have hhM : h * (M : ℝ) = ρ := by
      rw [hhdef]
      field_simp
    have hMh : (M : ℝ) * h = ρ := by rw [mul_comm, hhM]
    have hh_lt : h < δ := by
      have hNM : ρ / δ < M := by
        have hMge : (N0 : ℝ) ≤ (M : ℝ) := by
          rw [hMdef]
          exact_mod_cast (by omega : N0 ≤ N + 1)
        linarith
      rw [hhdef, div_lt_iff₀ hMpos]
      rw [div_lt_iff₀ hδpos] at hNM
      linarith
    have hsum_int : (∑ k ∈ Finset.range M,
          ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f x) =
        ∫ x in (0 : ℝ)..ρ, f x := by
      have hint : ∀ k < M, IntervalIntegrable f volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
        intro k hk
        have hk1 : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt hk
        have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
          have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          exact mul_le_mul_of_nonneg_right this hhpos.le
        have hbm : ((k + 1 : ℕ) : ℝ) * h ≤ ρ := by
          have hcast : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk1
          calc ((k + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h := by gcongr
            _ = ρ := by rw [mul_comm, hhM]
        have hcont : ContinuousOn f (Set.uIcc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)) := by
          apply hf.mono
          intro x hx
          rw [Set.uIcc_of_le hle] at hx
          exact ⟨(mul_nonneg (Nat.cast_nonneg k) hhpos.le).trans hx.1, hx.2.trans hbm⟩
        exact hcont.intervalIntegrable
      have h := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
        (a := fun k : ℕ => (k : ℝ) * h) (n := M) hint
      simpa [hMh] using h
    have htotal : h * ∑ i : Fin M, f (((i : ℕ) + 1 : ℝ) * h) -
          ∫ x in (0 : ℝ)..ρ, f x =
        ∑ k ∈ Finset.range M, (h * f (((k + 1 : ℕ) : ℝ) * h) -
          ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f x) := by
      rw [← hsum_int, Fin.sum_univ_eq_sum_range (fun k : ℕ => f (((k : ℕ) + 1 : ℝ) * h)) M]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      push_cast
      ring
    have hterm (k : ℕ) (hk : k < M) :
        |h * f (((k + 1 : ℕ) : ℝ) * h) -
          ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f x| ≤ (ε / (ρ + 1)) * h := by
      set a : ℝ := (k : ℝ) * h
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h with hbdef
      have hk1 : (k + 1 : ℕ) ≤ M := Nat.succ_le_of_lt hk
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := by
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_right this hhpos.le
      have hbm : b ≤ ρ := by
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk1
        calc b = ((k + 1 : ℕ) : ℝ) * h := rfl
          _ ≤ (M : ℝ) * h := by gcongr
          _ = ρ := by rw [mul_comm, hhM]
      have hba : b - a = h := by
        dsimp [a, b]
        push_cast
        ring
      have hcont : ContinuousOn f (Set.uIcc a b) := by
        apply hf.mono
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        exact ⟨ha0.trans hx.1, hx.2.trans hbm⟩
      have hint : IntervalIntegrable f volume a b := hcont.intervalIntegrable
      have hdist : ∀ x ∈ Set.Icc a b, dist (f b) (f x) < ε / (ρ + 1) := by
        intro x hx
        have hx' : x ∈ Set.Icc 0 ρ := ⟨ha0.trans hx.1, hx.2.trans hbm⟩
        have hb' : b ∈ Set.Icc 0 ρ := ⟨ha0.trans hab, hbm⟩
        have hd : dist b x < δ := by
          rw [Real.dist_eq]
          have hxle : x ≤ b := hx.2
          have hb_le : b ≤ x + h := by linarith [hx.1, hba]
          rw [abs_of_nonneg (sub_nonneg.mpr hxle)]
          linarith
        exact hδ b hb' x hx' hd
      have hconst_int : IntervalIntegrable (fun _ : ℝ => f b) volume a b := intervalIntegrable_const
      have hconst_eq : (∫ _ in a..b, f b) = h * f b := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      have hstep : h * f b - ∫ x in a..b, f x = ∫ x in a..b, (f b - f x) := by
        rw [intervalIntegral.integral_sub hconst_int hint, hconst_eq]
      calc |h * f b - ∫ x in a..b, f x|
          = |∫ x in a..b, (f b - f x)| := by rw [hstep]
        _ ≤ ∫ x in a..b, |f b - f x| :=
              intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ _ in a..b, (ε / (ρ + 1)) := by
              refine intervalIntegral.integral_mono_on hab (hconst_int.sub hint).abs
                intervalIntegrable_const fun x hx => ?_
              exact (hdist x hx).le
        _ = (ε / (ρ + 1)) * (b - a) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              ring
        _ = (ε / (ρ + 1)) * h := by rw [hba]
    have hbound : |h * ∑ i : Fin M, f (((i : ℕ) + 1 : ℝ) * h) -
          ∫ x in (0 : ℝ)..ρ, f x| < ε := by
      rw [htotal]
      calc |∑ k ∈ Finset.range M, (h * f (((k + 1 : ℕ) : ℝ) * h) -
              ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f x)|
          ≤ ∑ k ∈ Finset.range M, |h * f (((k + 1 : ℕ) : ℝ) * h) -
              ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), f x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range M, (ε / (ρ + 1)) * h :=
              Finset.sum_le_sum fun k hk => hterm k (Finset.mem_range.mp hk)
        _ = (ε / (ρ + 1)) * ρ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              calc (M : ℝ) * ((ε / (ρ + 1)) * h)
                  = (ε / (ρ + 1)) * ((M : ℝ) * h) := by ring
                _ = (ε / (ρ + 1)) * ρ := by rw [hMh]
        _ < ε := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < ρ + 1)]
              nlinarith [hε]
    have hgoal : dist ((ρ / (N + 1 : ℝ)) *
        ∑ i : Fin (N + 1), f (((i : ℕ) + 1 : ℝ) * (ρ / (N + 1 : ℝ))))
        (∫ x in (0 : ℝ)..ρ, f x) < ε := by
      rw [Real.dist_eq]
      have hgoal_eq : (ρ / (N + 1 : ℝ)) *
          ∑ i : Fin (N + 1), f (((i : ℕ) + 1 : ℝ) * (ρ / (N + 1 : ℝ))) =
          h * ∑ i : Fin M, f (((i : ℕ) + 1 : ℝ) * h) := by
        have hMcast : (N : ℝ) + 1 = (M : ℝ) := by
          rw [hMdef]
          simp [Nat.cast_add]
        rw [← hMdef, hMcast, ← hhdef]
      rw [hgoal_eq]
      exact hbound
    exact hgoal

section RSumLaw

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def uPart (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ)
    (i : Fin (N + 1)) : I :=
  ⟨vPart ρ N i, (vPart_pos hρ0 N i).le, by
    have h := vPart_le_rho hρ0.le N i
    linarith⟩

private noncomputable def RSum (Z : I → Ω → ℝ) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin (N + 1), cPart ρ N i * Z (uPart ρ hρ0 hρ1 N i) ω

private lemma hasGaussianLaw_RSum {Z : I → Ω → ℝ} (hZ : IsPreBrownianBridgeReal Z P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    HasGaussianLaw (RSum Z ρ hρ0 hρ1 N) P ∧
      ∫ ω, RSum Z ρ hρ0 hρ1 N ω ∂P = 0 ∧
      Var[RSum Z ρ hρ0 hρ1 N; P] = ∫ t in (0 : ℝ)..1, bridgeKernelPartialSum ρ N t ^ 2 := by
  have hgauss : HasGaussianLaw (RSum Z ρ hρ0 hρ1 N) P := by
    have h := (Kallenberg.isGaussianProcess_iff_linearCombination (P := P) (X := Z)).1
      hZ.isGaussianProcess
    have h' := h (N + 1) (uPart ρ hρ0 hρ1 N) (cPart ρ N)
    exact h'
  have hmean : ∫ ω, RSum Z ρ hρ0 hρ1 N ω ∂P = 0 := by
    unfold RSum
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, hZ.integral_eval, mul_zero, Finset.sum_const_zero]
    · intro i _
      have hmem : MemLp (Z (uPart ρ hρ0 hρ1 N i)) 2 P :=
        (hZ.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      exact (hmem.integrable (by norm_num)).const_mul _
  have hvar : Var[RSum Z ρ hρ0 hρ1 N; P] = ∫ t in (0 : ℝ)..1, bridgeKernelPartialSum ρ N t ^ 2 := by
    rw [variance_of_integral_eq_zero hgauss.aemeasurable hmean]
    have hsq := integral_sq_bridge_linearCombination (P := P) hZ
      (uPart ρ hρ0 hρ1 N) (cPart ρ N)
    have hK : (fun t : ℝ ↦ (∑ i, cPart ρ N i *
        bridgeKernel ((uPart ρ hρ0 hρ1 N i : I) : ℝ) t) ^ 2) =
        fun t ↦ bridgeKernelPartialSum ρ N t ^ 2 := by
      funext t
      unfold bridgeKernelPartialSum
      rfl
    rw [hK] at hsq
    simpa [RSum] using hsq
  exact ⟨hgauss, hmean, hvar⟩

end RSumLaw

/-! ### Limits of Gaussian variables independent of a σ-field -/

section GaussianLimits

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω}

/-- An almost sure limit of centered Gaussian variables whose variances converge is centered
Gaussian. -/
private lemma hasLaw_gaussianReal_of_tendsto {Q : Measure Ω} [IsProbabilityMeasure Q] {Z : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} {v : ℕ → ℝ≥0} {w : ℝ≥0} (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 (v k)) Q)
    (hY : Measurable Y) (hv : Tendsto v atTop (𝓝 w))
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ Z k ω) atTop (𝓝 (Y ω))) : HasLaw Y (gaussianReal 0 w) Q := by
  refine ⟨hY.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hcf (X : Ω → ℝ) (hX : AEMeasurable X Q) :
      charFun (Q.map X) u = ∫ ω, Complex.exp ((u * X ω : ℝ) * Complex.I) ∂Q := by
    rw [charFun_apply_real, integral_map hX (by fun_prop)]
    simp
  have h1 : Tendsto (fun k ↦ charFun (Q.map (Z k)) u) atTop (𝓝 (charFun (Q.map Y) u)) := by
    rw [hcf _ hY.aemeasurable]
    simp_rw [fun k ↦ hcf _ (hZ k).aemeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ ?_) (integrable_const _)
      (fun k ↦ ?_) ?_
    · have := (hZ k).aemeasurable
      exact (by fun_prop : AEMeasurable (fun ω ↦ Complex.exp ((u * Z k ω : ℝ) * Complex.I)) Q).aestronglyMeasurable
    · filter_upwards with ω
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hlim] with ω hω
      have hc : Continuous fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I) := by fun_prop
      exact (hc.tendsto (Y ω)).comp hω
  have h2 : Tendsto (fun k ↦ charFun (Q.map (Z k)) u) atTop (𝓝 (charFun (gaussianReal 0 w) u)) := by
    simp_rw [fun k ↦ (hZ k).map_eq, charFun_gaussianReal]
    have hc : Continuous fun x : ℝ≥0 ↦
        Complex.exp (u * ((0 : ℝ) : ℂ) * Complex.I - ((x : ℝ) : ℂ) * u ^ 2 / 2) := by fun_prop
    exact (hc.tendsto w).comp hv
  exact tendsto_nhds_unique h1 h2

/-- An almost sure limit of centered Gaussian variables, each independent of a σ-field, whose
variances converge, is centered Gaussian and independent of the σ-field. -/
private lemma hasLaw_and_indep_of_tendsto {P : Measure Ω} [IsProbabilityMeasure P]
    (h𝓖 : 𝓖 ≤ m) {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ≥0} {w : ℝ≥0} (hZm : ∀ k, Measurable (Z k))
    (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 (v k)) P ∧
      Indep (MeasurableSpace.comap (Z k) inferInstance) 𝓖 P)
    (hY : Measurable Y) (hv : Tendsto v atTop (𝓝 w))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z k ω) atTop (𝓝 (Y ω))) :
    HasLaw Y (gaussianReal 0 w) P ∧ Indep (MeasurableSpace.comap Y inferInstance) 𝓖 P := by
  have hYlaw := hasLaw_gaussianReal_of_tendsto (fun k ↦ (hZ k).1) hY hv hlim
  refine ⟨hYlaw, (Indep_iff _ _ _).2 ?_⟩
  rintro _ A ⟨S, hS, rfl⟩ hA
  have hAm : MeasurableSet A := h𝓖 A hA
  by_cases h0 : P A = 0
  · rw [h0, mul_zero]
    exact measure_mono_null Set.inter_subset_right h0
  have : IsProbabilityMeasure (cond P A) := cond_isProbabilityMeasure h0
  have hc : HasLaw Y (gaussianReal 0 w) (cond P A) := by
    refine hasLaw_gaussianReal_of_tendsto (Z := Z) (v := v) (fun k ↦ ⟨(hZm k).aemeasurable, ?_⟩) hY hv
      (cond_absolutelyContinuous.ae_le hlim)
    rw [← (hZ k).1.map_eq]
    ext T hT
    rw [Measure.map_apply (hZm k) hT, Measure.map_apply (hZm k) hT, cond_apply hAm, Set.inter_comm,
      (Indep_iff _ _ _).1 (hZ k).2 _ A ⟨T, hT, rfl⟩ hA, mul_comm (P _), ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top P A), one_mul]
  have h1 : cond P A (Y ⁻¹' S) = P (Y ⁻¹' S) := by
    rw [← Measure.map_apply hY hS, ← Measure.map_apply hY hS, hc.map_eq, hYlaw.map_eq]
  rw [cond_apply hAm] at h1
  rw [← h1, Set.inter_comm, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top P A), one_mul]

end GaussianLimits

/-! ### Processes with Gaussian increments independent of the past -/

section GaussianMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- An adapted process starting from `0`, whose increments are independent of the past and centered
Gaussian with variances `v t - v s`, is a martingale `B`, and `B² - v` is a martingale. -/
private lemma martingale_and_sq_sub_of_gaussian_increments {B : ℝ≥0 → Ω → ℝ} {v : ℝ≥0 → ℝ≥0} (hv : Monotone v)
    (hB : Adapted 𝓕 B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hinc : ∀ s t, s ≤ t → HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (v t - v s)) P ∧
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝓕 s) P) :
    Martingale B 𝓕 P ∧ Martingale (fun t ω ↦ B t ω * B t ω - (v t : ℝ)) 𝓕 P := by
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB t).mono (𝓕.le t) le_rfl
  have hDmem (s t : ℝ≥0) (hst : s ≤ t) : MemLp (fun ω ↦ B t ω - B s ω) 2 P :=
    (hinc s t hst).1.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hmem (t : ℝ≥0) : MemLp (B t) 2 P := by
    refine (memLp_congr_ae ?_).1 (hDmem 0 t zero_le)
    filter_upwards [h0] with ω hω
    rw [hω, sub_zero]
  have hE (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f) :
      P[fun ω ↦ f (B t ω - B s ω) | 𝓕 s] =ᵐ[P] fun _ ↦ ∫ x, f x ∂gaussianReal 0 (v t - v s) := by
    have hDm : Measurable fun ω ↦ B t ω - B s ω := (hBm t).sub (hBm s)
    have h := condExp_indep_eq (μ := P) (f := fun ω ↦ f (B t ω - B s ω)) hDm.comap_le (𝓕.le s)
      (hf.comp (comap_measurable _)).stronglyMeasurable (hinc s t hst).2
    refine h.trans (.of_forall fun _ ↦ ?_)
    exact (hinc s t hst).1.integral_comp hf.aestronglyMeasurable
  have hE1 (s t : ℝ≥0) (hst : s ≤ t) : P[fun ω ↦ B t ω - B s ω | 𝓕 s] =ᵐ[P] fun _ ↦ 0 := by
    have h := hE s t hst id measurable_id
    simpa using h
  have hE2 (s t : ℝ≥0) (hst : s ≤ t) :
      P[fun ω ↦ (B t ω - B s ω) ^ 2 | 𝓕 s] =ᵐ[P] fun _ ↦ (v t : ℝ) - v s := by
    refine (hE s t hst (· ^ 2) (by fun_prop)).trans (.of_forall fun _ ↦ ?_)
    have h := variance_of_integral_eq_zero (μ := gaussianReal 0 (v t - v s)) (X := id) aemeasurable_id (by simp)
    rw [variance_id_gaussianReal] at h
    simpa [NNReal.coe_sub (hv hst)] using h.symm
  refine ⟨⟨hB.stronglyAdapted, fun s t hst ↦ ?_⟩, ⟨fun t ↦
    (((hB t).mul (hB t)).sub measurable_const).stronglyMeasurable, fun s t hst ↦ ?_⟩⟩
  · have h := condExp_sub ((hmem t).integrable (by norm_num)) ((hmem s).integrable (by norm_num)) (𝓕 s) (μ := P)
    rw [condExp_of_stronglyMeasurable (𝓕.le s) (hB.stronglyAdapted s) ((hmem s).integrable (by norm_num))] at h
    filter_upwards [h, hE1 s t hst] with ω h1 h2
    have h3 : (P[B t - B s | 𝓕 s]) ω = 0 := h2
    rw [h3] at h1
    simp only [Pi.sub_apply] at h1
    linarith
  · have hD := hDmem s t hst
    have hN : Integrable (fun ω ↦ B s ω * B s ω - (v t : ℝ)) P :=
      ((hmem s).integrable_mul (hmem s)).sub (integrable_const _)
    have hcr : Integrable ((fun ω ↦ 2 * B s ω) * fun ω ↦ B t ω - B s ω) P :=
      ((hmem s).const_mul (2 : ℝ)).integrable_mul hD
    have hdec : (fun ω ↦ B t ω * B t ω - (v t : ℝ)) = (fun ω ↦ B s ω * B s ω - (v t : ℝ)) +
        ((fun ω ↦ (B t ω - B s ω) ^ 2) + (fun ω ↦ 2 * B s ω) * fun ω ↦ B t ω - B s ω) := by
      funext ω
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    have h1 := condExp_add hN (hD.integrable_sq.add hcr) (𝓕 s) (μ := P)
    have h2 := condExp_add hD.integrable_sq hcr (𝓕 s) (μ := P)
    have h3 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s) (f := fun ω ↦ 2 * B s ω)
      (g := fun ω ↦ B t ω - B s ω) (measurable_const.mul (hB s)).stronglyMeasurable hcr
      (hD.integrable (by norm_num))
    have h0 : P[fun ω ↦ B s ω * B s ω - (v t : ℝ) | 𝓕 s] = fun ω ↦ B s ω * B s ω - (v t : ℝ) :=
      condExp_of_stronglyMeasurable (𝓕.le s) (((hB s).mul (hB s)).sub measurable_const).stronglyMeasurable hN
    rw [h0] at h1
    change P[fun ω ↦ B t ω * B t ω - (v t : ℝ) | 𝓕 s] =ᵐ[P] _
    rw [hdec]
    filter_upwards [h1, h2, h3, hE1 s t hst, hE2 s t hst] with ω h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.mul_apply, h4, h5]
    ring

end GaussianMartingale

/-! ### The law of `Z ρ + ∫_0^ρ Z v / (1 - v) dv` for a bridge `Z` -/

section BridgeIntegral

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a Brownian bridge `Z` independent of `𝓖`, the variable `c (Z ρ + ∫_0^ρ Z v / (1 - v) dv)`
has law `N(0, c² ρ)` and is independent of `𝓖`. -/
private lemma hasLaw_and_indep_bridge_add_integral {Z : I → Ω → ℝ} (hZ : IsBrownianBridgeReal Z P)
    (hZm : ∀ i, Measurable (Z i)) (h𝓖 : 𝓖 ≤ m)
    (hind : Indep (MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance) 𝓖 P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (c : ℝ) {Y : Ω → ℝ} (hY : Measurable Y) {w : ℝ≥0}
    (hw : (w : ℝ) = c ^ 2 * ρ)
    (hYeq : ∀ᵐ ω ∂P, Y ω = c * (Z ⟨ρ, hρ0.le, hρ1.le⟩ ω +
      ∫ x in (0 : ℝ)..ρ, Z (Set.projIcc 0 1 zero_le_one x) ω / (1 - x))) :
    HasLaw Y (gaussianReal 0 w) P ∧ Indep (MeasurableSpace.comap Y inferInstance) 𝓖 P := by
  have hRm (N : ℕ) : Measurable (RSum Z ρ hρ0 hρ1 N) := by
    unfold RSum
    exact Finset.measurable_sum _ fun i _ ↦ (hZm _).const_mul _
  let V : ℕ → ℝ := fun N ↦ ∫ t in (0 : ℝ)..1, bridgeKernelPartialSum ρ N t ^ 2
  refine hasLaw_and_indep_of_tendsto h𝓖 (Z := fun N ω ↦ c * RSum Z ρ hρ0 hρ1 N ω)
    (v := fun N ↦ (c ^ 2 * V N).toNNReal) (fun N ↦ (hRm N).const_mul c) (fun N ↦ ⟨?_, ?_⟩) hY ?_ ?_
  · obtain ⟨hg, hmean, hvar⟩ := hasGaussianLaw_RSum hZ.toIsPreBrownianBridgeReal hρ0 hρ1 N
    have h1 : HasLaw (RSum Z ρ hρ0 hρ1 N) (gaussianReal 0 (V N).toNNReal) P :=
      ⟨hg.aemeasurable, by rw [hg.map_eq_gaussianReal, hmean, hvar]⟩
    have h2 := gaussianReal_const_mul h1 c
    rw [mul_zero] at h2
    convert h2 using 2
    ext
    have hVnn : 0 ≤ V N := by
      rw [show V N = _ from hvar.symm]
      exact variance_nonneg _ _
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, Real.coe_toNNReal _ hVnn]
    rfl
  · refine indep_of_indep_of_le_left hind ?_
    have e : (fun ω ↦ c * RSum Z ρ hρ0 hρ1 N ω) =
        (fun z : I → ℝ ↦ c * ∑ i, cPart ρ N i * z (uPart ρ hρ0 hρ1 N i)) ∘ fun ω i ↦ Z i ω := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  · have h := (tendsto_integral_KPart_sq hρ0 hρ1).const_mul (c ^ 2)
    have h' := (continuous_real_toNNReal.tendsto _).comp h
    rwa [← hw, Real.toNNReal_coe] at h'
  · filter_upwards [hZ.cont, hYeq] with ω hc hω
    rw [hω]
    refine Tendsto.const_mul c ?_
    let f : ℝ → ℝ := fun x ↦ Z (Set.projIcc 0 1 zero_le_one x) ω / (1 - x)
    have hf : ContinuousOn f (Set.Icc 0 ρ) := by
      refine ContinuousOn.div (hc.comp continuous_projIcc).continuousOn (by fun_prop) fun x hx ↦ ?_
      linarith [hx.2]
    have h := (tendsto_uniform_riemannSum_right hρ0.le hf).const_add (Z ⟨ρ, hρ0.le, hρ1.le⟩ ω)
    refine h.congr fun N ↦ ?_
    have hproj (i : Fin (N + 1)) : Set.projIcc (0 : ℝ) 1 zero_le_one (vPart ρ N i) = uPart ρ hρ0 hρ1 N i :=
      Set.projIcc_of_mem zero_le_one (uPart ρ hρ0 hρ1 N i).2
    have hlast : uPart ρ hρ0 hρ1 N ⟨N, Nat.lt_succ_self N⟩ = ⟨ρ, hρ0.le, hρ1.le⟩ := Subtype.ext (vPart_last N)
    have hsplit : RSum Z ρ hρ0 hρ1 N ω =
        (∑ i : Fin (N + 1), (if (i : ℕ) = N then 1 else 0) * Z (uPart ρ hρ0 hρ1 N i) ω) +
          ∑ i : Fin (N + 1), bridgeKernelPartialSumBound ρ N / (1 - vPart ρ N i) * Z (uPart ρ hρ0 hρ1 N i) ω := by
      unfold RSum cPart
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, add_comm, add_comm (Finset.sum _ _)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change bridgeKernelPartialSumBound ρ N * (Z (Set.projIcc 0 1 zero_le_one (vPart ρ N i)) ω / (1 - vPart ρ N i)) = _
      rw [hproj]
      ring
    · rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
      · rw [ite_eq_left rfl, one_mul, hlast]
      · intro i _ hi
        rw [ite_eq_right fun h ↦ hi (Fin.ext h), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

end BridgeIntegral

/-! ### The drift of a path -/

section Drift

/-- The integrand `x r / (1 - r)` of the drift, as a function on `ℝ`. -/
private noncomputable def driftIntegrand (x : ℝ≥0 → ℝ) (r : ℝ) : ℝ :=
  x r.toNNReal / (1 - (r.toNNReal : ℝ))

/-- The integral `∫_0^{t ∧ 1} x s / (1 - s) ds`. -/
private noncomputable def drift (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in Set.Ioc 0 (min t 1), x s / (1 - (s : ℝ)) ∂lebesgueNNReal

private lemma drift_eq (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    drift x t = ∫ r in (0 : ℝ)..((min t 1 : ℝ≥0) : ℝ), driftIntegrand x r := by
  have h := setIntegral_Ioc_lebesgueNNReal_eq (g := fun s ↦ x s / (1 - (s : ℝ)))
    (zero_le : (0 : ℝ≥0) ≤ min t 1)
  rw [NNReal.coe_zero] at h
  exact h

private lemma drift_min_one (x : ℝ≥0 → ℝ) (t : ℝ≥0) : drift x (min t 1) = drift x t := by
  unfold drift
  rw [min_assoc, min_self]

private lemma intervalIntegrable_driftIntegrand {x : ℝ≥0 → ℝ} (hx : Continuous x)
    (h : IntegrableOn (fun s : ℝ≥0 ↦ x s / (1 - (s : ℝ))) (Set.Ioc 0 1) lebesgueNNReal) :
    IntervalIntegrable (driftIntegrand x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hm : Measurable (driftIntegrand x) :=
    (hx.measurable.comp measurable_real_toNNReal).div (by fun_prop)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have h2 := h.2
  unfold HasFiniteIntegral at h2 ⊢
  rw [setLIntegral_Ioc_lebesgueNNReal_eq, NNReal.coe_zero, NNReal.coe_one] at h2
  exact h2

private lemma coe_min_one_mem (t : ℝ≥0) : ((min t 1 : ℝ≥0) : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le zero_le_one]
  exact ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (min_le_right t 1)⟩

private lemma continuous_primitive_min_one {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) :
    Continuous fun t : ℝ≥0 ↦ ∫ r in (0 : ℝ)..((min t 1 : ℝ≥0) : ℝ), q r :=
  (intervalIntegral.continuousOn_primitive_interval' hq Set.left_mem_uIcc).comp_continuous
    (by fun_prop) coe_min_one_mem

private lemma primitive_min_one_sub {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (s t : ℝ≥0) :
    (∫ r in (0 : ℝ)..((min t 1 : ℝ≥0) : ℝ), q r) - ∫ r in (0 : ℝ)..((min s 1 : ℝ≥0) : ℝ), q r =
      ∫ r in ((min s 1 : ℝ≥0) : ℝ)..((min t 1 : ℝ≥0) : ℝ), q r :=
  intervalIntegral.integral_interval_sub_left
    (hq.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (coe_min_one_mem t)))
    (hq.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (coe_min_one_mem s)))

private lemma locallyBoundedVariationOn_drift {x : ℝ≥0 → ℝ}
    (hq : IntervalIntegrable (driftIntegrand x) volume 0 1) :
    LocallyBoundedVariationOn (fun t ↦ -drift x t) Set.univ := by
  refine Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_abs_sub_le
    (g := fun t ↦ ∫ r in (0 : ℝ)..((min t 1 : ℝ≥0) : ℝ), |driftIntegrand x r|) fun s t hst ↦ ?_
  rw [primitive_min_one_sub hq.abs, neg_sub_neg, abs_sub_comm, drift_eq, drift_eq, primitive_min_one_sub hq]
  exact intervalIntegral.abs_integral_le_integral_abs (NNReal.coe_le_coe.2 (min_le_min_right 1 hst))

/-- The drift at time `t` of a continuous process is measurable for a σ-field that contains the
process up to time `t`. -/
private lemma measurable_drift {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hW : ∀ s ≤ t, Measurable (W s)) (hc : ∀ ω, Continuous fun s ↦ W s ω) :
    Measurable fun ω ↦ drift (fun s ↦ W s ω) t := by
  have hu : Measurable (Function.uncurry fun s ω ↦ W (min s t) ω) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (hc ω).comp (continuous_id.min continuous_const)) fun s ↦ hW _ (min_le_right s t)
  have hf : Measurable fun p : ℝ≥0 × Ω ↦ W (min p.1 t) p.2 / (1 - (p.1 : ℝ)) :=
    Measurable.div hu (by fun_prop)
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) (min t 1))) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top lebesgueNNReal_Ioc_unit_lt_top.ne
      (measure_mono (Set.Ioc_subset_Ioc_right (min_le_right t 1))))
  have h := (hf.stronglyMeasurable.integral_prod_left'
    (μ := lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) (min t 1)))).measurable
  have e : (fun ω ↦ drift (fun s ↦ W s ω) t) =
      fun ω ↦ ∫ s in Set.Ioc 0 (min t 1), W (min s t) ω / (1 - (s : ℝ)) ∂lebesgueNNReal := by
    funext ω
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [min_eq_left (hs.2.trans (min_le_left t 1))]
  rw [e]
  exact h

/-- The increments of `x + ∫ x / (1 - s)` after the time `s`, in terms of the centered and rescaled
future of `x`. -/
private lemma add_drift_sub {x : ℝ≥0 → ℝ} (hx : Continuous x)
    (hq : IntervalIntegrable (driftIntegrand x) volume 0 1) {s u : ℝ≥0} (hsu : s < u) (hu : u < 1)
    {ρ : ℝ} (hρ : (1 - (s : ℝ)) * ρ = u - s) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : I → ℝ}
    (hz : ∀ i, z i = (x (s + (1 - s) * unitInterval.toNNReal i) - (1 - (i : ℝ)) * x s) / √(1 - (s : ℝ))) :
    (x u + drift x u) - (x s + drift x s) = √(1 - (s : ℝ)) * (z ⟨ρ, hρ0.le, hρ1.le⟩ +
      ∫ v in (0 : ℝ)..ρ, z (Set.projIcc 0 1 zero_le_one v) / (1 - v)) := by
  have hs1 : s < 1 := hsu.trans hu
  have h1s : 0 < 1 - (s : ℝ) := sub_pos.2 (by exact_mod_cast hs1)
  have hc : 0 < √(1 - (s : ℝ)) := Real.sqrt_pos.2 h1s
  set c := √(1 - (s : ℝ))
  have hzc : Continuous z := by
    rw [funext hz]
    have : Continuous unitInterval.toNNReal := unitInterval.toNNReal_continuous
    fun_prop
  have hcoe (i : I) : ((s + (1 - s) * unitInterval.toNNReal i : ℝ≥0) : ℝ) = s + (1 - s) * (i : ℝ) := by
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hs1.le, unitInterval.coe_toNNReal, NNReal.coe_one]
  have harg (i : I) : ((s : ℝ) + (1 - s) * (i : ℝ)).toNNReal = s + (1 - s) * unitInterval.toNNReal i := by
    rw [← hcoe, Real.toNNReal_coe]
  have hkey : ∀ v ∈ Set.uIcc 0 ρ, (1 - (s : ℝ)) * driftIntegrand x (s + (1 - s) * v) =
      c * (z (Set.projIcc 0 1 zero_le_one v) / (1 - v)) + x s := by
    intro v hv
    rw [Set.uIcc_of_le hρ0.le] at hv
    have hv1 : v < 1 := hv.2.trans_lt hρ1
    have hvI : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1, hv1.le⟩
    rw [Set.projIcc_of_mem zero_le_one hvI, hz, driftIntegrand, harg ⟨v, hvI⟩, hcoe ⟨v, hvI⟩]
    have h1 : 1 - v ≠ 0 := by linarith
    have h2 : 1 - ((s : ℝ) + (1 - s) * v) = (1 - s) * (1 - v) := by ring
    rw [h2]
    field_simp
    ring
  have hend : s + (1 - s) * unitInterval.toNNReal ⟨ρ, hρ0.le, hρ1.le⟩ = u := by
    ext
    rw [hcoe]
    change (s : ℝ) + (1 - s) * ρ = u
    rw [hρ]
    ring
  have hzρ : c * z ⟨ρ, hρ0.le, hρ1.le⟩ = x u - (1 - ρ) * x s := by
    rw [hz, hend, mul_div_cancel₀ _ hc.ne']
  have hD : drift x u - drift x s =
      c * (∫ v in (0 : ℝ)..ρ, z (Set.projIcc 0 1 zero_le_one v) / (1 - v)) + ρ * x s := by
    have hcomp := intervalIntegral.integral_comp_add_mul (a := 0) (b := ρ) (driftIntegrand x) h1s.ne' (s : ℝ)
    rw [mul_zero, add_zero, hρ, add_sub_cancel, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ h1s.ne'] at hcomp
    rw [drift_eq, drift_eq, primitive_min_one_sub hq, min_eq_left hs1.le, min_eq_left hu.le, ← hcomp,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hkey,
      intervalIntegral.integral_add ?_ intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    refine (ContinuousOn.intervalIntegrable ?_).const_mul c
    refine ContinuousOn.div (hzc.comp continuous_projIcc).continuousOn (by fun_prop) fun v hv ↦ ?_
    rw [Set.uIcc_of_le hρ0.le] at hv
    linarith [hv.2]
  rw [mul_add, hzρ]
  linarith

end Drift

/-! ### The semi-martingale decomposition -/

section Decomposition

/-- [kallenberg2021], before Theorem 19.9: an `𝓕`-Brownian bridge `X` is a continuous
semi-martingale on `[0, 1]`, with drift `-∫_0^t X_s / (1 - s) ds`, and its martingale component is a
standard `𝓕`-Brownian motion on `[0, 1]`. -/
theorem exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    ∃ B A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X B A ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ X s ω / (1 - (s : ℝ))) (Set.Ioc 0 1) lebesgueNNReal ∧
        ∀ t : ℝ≥0, A t ω = -∫ s in Set.Ioc 0 (min t 1), X s ω / (1 - (s : ℝ)) ∂lebesgueNNReal) ∧
        IsCovariation 𝓕 P B B (fun t _ ↦ (min t 1 : ℝ≥0)) ∧ HasIndepFutureIncrements B 𝓕 P ∧
          ∀ s t : ℝ≥0, s ≤ t → t ≤ 1 → HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
  obtain ⟨Y, hYad, hYm, hYc, -, hYjoint, hYX⟩ := exists_continuous_adapted_version h𝓕 hX
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  -- integrability of the drift
  have hYβ (s : ℝ≥0) (hs : s ∈ Set.Ioc (0 : ℝ≥0) 1) : bridgeFuture X 0 (nnrealToUnitInterval s) =ᵐ[P] Y s := by
    filter_upwards [hYX, hX.zero] with ω h1 h2
    rw [bridgeFuture_zero_toI, h2, mul_zero, sub_zero, min_eq_left hs.2, h1]
  have hYint : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ Y s ω / (1 - (s : ℝ))) (Set.Ioc 0 1) lebesgueNNReal := by
    refine ae_integrableOn_div_one_sub_of_measurable hYjoint (fun s hs ↦ ?_) fun s hs ↦ ?_
    · exact (memLp_congr_ae (hYβ s hs)).1
        ((hX.isBrownianBridgeReal 0 zero_lt_one).isGaussianProcess.hasGaussianLaw_eval (nnrealToUnitInterval s)).memLp_two
    · have h := integral_sq_bridgeFuture_zero hX (nnrealToUnitInterval s)
      rw [toI_eq_self hs.2] at h
      rw [← h]
      exact integral_congr_ae ((hYβ s hs).symm.fun_comp (· ^ 2))
  have hq : ∀ᵐ ω ∂P, IntervalIntegrable (driftIntegrand fun s ↦ Y s ω) volume 0 1 := by
    filter_upwards [hYint] with ω hω using intervalIntegrable_driftIntegrand (hYc ω) hω
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ drift (fun s ↦ Y s ω) t
  have hDad : Adapted 𝓕 D := fun t ↦ by
    let _ : MeasurableSpace Ω := 𝓕 t
    exact measurable_drift (fun s hs ↦ (hYad s).mono (𝓕.mono hs) le_rfl) hYc
  have hDc : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω := by
    filter_upwards [hq] with ω hω
    simp only [D, drift_eq]
    exact continuous_primitive_min_one hω
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω + D t ω
  have hBad : Adapted 𝓕 B := fun t ↦ (hYad t).add (hDad t)
  have hBm (t : ℝ≥0) : Measurable (B t) := (hBad t).mono (𝓕.le t) le_rfl
  have hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω := by
    filter_upwards [hDc] with ω hω using (hYc ω).add hω
  have hD0 (ω : Ω) : D 0 ω = 0 := by simp [D, drift]
  -- the increments
  have hinc1 (s u : ℝ≥0) (hsu : s < u) (hu : u < 1) :
      HasLaw (fun ω ↦ B u ω - B s ω) (gaussianReal 0 (u - s)) P ∧
        Indep (MeasurableSpace.comap (fun ω ↦ B u ω - B s ω) inferInstance) (𝓕 s) P := by
    have hs1 : s < 1 := hsu.trans hu
    have hs1' : 0 < 1 - (s : ℝ) := sub_pos.2 (by exact_mod_cast hs1)
    have hsu' : (s : ℝ) < u := by exact_mod_cast hsu
    have hu' : (u : ℝ) < 1 := by exact_mod_cast hu
    have hρ0 : 0 < ((u : ℝ) - s) / (1 - s) := div_pos (by linarith) hs1'
    have hρ1 : ((u : ℝ) - s) / (1 - s) < 1 := (div_lt_one hs1').2 (by linarith)
    refine hasLaw_and_indep_bridge_add_integral (hX.isBrownianBridgeReal s hs1)
      (fun i ↦ ((hXm _).sub ((hXm _).const_mul _)).div_const _) (𝓕.le s) (hX.indep s hs1) hρ0 hρ1
      √(1 - (s : ℝ)) ((hBm u).sub (hBm s)) ?_ ?_
    · rw [Real.sq_sqrt hs1'.le, NNReal.coe_sub hsu.le]
      field_simp
    · filter_upwards [hYX, hq] with ω h1 h2
      refine add_drift_sub (hYc ω) h2 hsu hu (by field_simp) hρ0 hρ1 (z := fun i ↦ bridgeFuture X s i ω) fun i ↦ ?_
      rw [h1, h1]
      rfl
  have hinc2 (s u : ℝ≥0) (hsu : s < u) (hu : u ≤ 1) :
      HasLaw (fun ω ↦ B u ω - B s ω) (gaussianReal 0 (u - s)) P ∧
        Indep (MeasurableSpace.comap (fun ω ↦ B u ω - B s ω) inferInstance) (𝓕 s) P := by
    obtain ⟨r, -, hr, hrlim⟩ := exists_seq_strictMono_tendsto' hsu
    refine hasLaw_and_indep_of_tendsto (𝓕.le s) (Z := fun k ω ↦ B (r k) ω - B s ω) (v := fun k ↦ r k - s)
      (fun k ↦ (hBm _).sub (hBm s)) (fun k ↦ hinc1 s (r k) (hr k).1 ((hr k).2.trans_le hu))
      ((hBm u).sub (hBm s)) (hrlim.sub tendsto_const_nhds) ?_
    filter_upwards [hBc] with ω hω
    exact ((hω.tendsto u).comp hrlim).sub_const _
  have hmin : ∀ᵐ ω ∂P, ∀ t, B t ω = B (min t 1) ω := by
    filter_upwards [hYX, hX.eq_zero] with ω h1 h2 t
    have hY : Y t ω = Y (min t 1) ω := by
      rcases le_total t 1 with ht | ht
      · rw [min_eq_left ht]
      · rw [min_eq_right ht, h1, h1, h2 t ht, h2 1 le_rfl]
    simp only [B, D, drift_min_one, hY]
  have hinc (s t : ℝ≥0) (hst : s ≤ t) :
      HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (min t 1 - min s 1)) P ∧
        Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (𝓕 s) P := by
    refine hasLaw_and_indep_of_tendsto (𝓕.le s) (Z := fun _ ω ↦ B (min t 1) ω - B (min s 1) ω)
      (v := fun _ ↦ min t 1 - min s 1) (fun _ ↦ (hBm _).sub (hBm _)) (fun _ ↦ ?_)
      ((hBm t).sub (hBm s)) tendsto_const_nhds ?_
    · rcases (min_le_min_right 1 hst).eq_or_lt with h | h
      · simp only [h, sub_self, tsub_self, gaussianReal_zero_var, MeasurableSpace.comap_const]
        exact ⟨⟨aemeasurable_const, by simp⟩, indep_bot_left _⟩
      · have hs : min s 1 = s := by
          refine min_eq_left (le_of_not_ge fun hs ↦ ?_)
          rw [min_eq_right hs, min_eq_right (hs.trans hst)] at h
          exact lt_irrefl _ h
        rw [hs] at h ⊢
        exact hinc2 s _ h (min_le_right t 1)
    · filter_upwards [hmin] with ω hω
      rw [hω t, hω s]
      exact tendsto_const_nhds
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [hYX, hX.zero] with ω h1 h2
    simp only [B, hD0, h1, h2, add_zero]
  have hmono : Monotone fun t : ℝ≥0 ↦ min t 1 := fun _ _ h ↦ min_le_min_right 1 h
  obtain ⟨hM1, hM2⟩ := martingale_and_sq_sub_of_gaussian_increments hmono hBad hB0 hinc
  refine ⟨B, fun t ω ↦ -D t ω, ?_, ?_, ?_, ?_, fun s t hst ht ↦ ?_⟩
  · exact
      { adapted := hX.adapted
        isContinuousLocalMartingale :=
          { toIsLocalMartingale := Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hM1
            continuous := hBc }
        adapted_variation := fun t ↦ (hDad t).neg
        continuous_variation := by filter_upwards [hDc] with ω hω using hω.neg
        zero_variation := .of_forall fun ω ↦ by simp only [hD0, neg_zero]
        hasLocallyFiniteVariation := by
          filter_upwards [hq] with ω hω using locallyBoundedVariationOn_drift hω
        indistinguishable := by
          filter_upwards [hYX] with ω hω t
          simp only [B, hω t]
          ring }
  · filter_upwards [hYX, hYint] with ω h1 h2
    simp only [h1] at h2
    refine ⟨h2, fun t ↦ ?_⟩
    simp only [D, drift, h1]
  · exact
      { continuous := .of_forall fun _ ↦ by fun_prop
        zero := .of_forall fun _ ↦ by simp
        hasLocallyFiniteVariation := .of_forall fun _ ↦
          MonotoneOn.locallyBoundedVariationOn (s := Set.univ)
            ((NNReal.coe_mono.comp hmono).monotoneOn Set.univ)
        isLocalMartingale := Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hM2 }
  · exact Kallenberg.hasIndepFutureIncrements_iff_forall_le.2 ⟨hBad, fun s t hst ↦ (hinc s t hst).2⟩
  · have h := (hinc s t hst).1
    rwa [min_eq_left ht, min_eq_left (hst.trans ht)] at h

end Decomposition

end Kallenberg.Internal.BrownianCalculus
