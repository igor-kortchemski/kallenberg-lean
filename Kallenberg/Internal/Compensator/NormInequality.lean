/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Internal.Compensator.DualPredictable
public import Kallenberg.Internal.Compensator.Augmentation
public import Kallenberg.Internal.Compensator.PredictableTimeCriteria
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import all Kallenberg.Internal.Compensator.DualPredictable

/-! # Auxiliary results ([kallenberg2021], 10.20)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.RandomMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 3600

namespace Kallenberg.Internal.Compensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Proposition 10.20, first remark: a left-continuous process is predictable iff
it is adapted. -/
theorem isStronglyPredictable_iff_adapted_of_isLeftContinuous {A : ℝ≥0 → Ω → ℝ}
    (hlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω) : IsStronglyPredictable 𝓕 A ↔ Adapted 𝓕 A := by
  constructor
  · intro h
    exact h.stronglyAdapted.adapted
  · intro h
    exact isStronglyPredictable_of_isLeftContinuous h.stronglyAdapted hlc

private lemma integral_rpow_mul_sub_eq (a p : ℝ) (ha : 0 ≤ a) (hp : 1 < p) :
    a ^ p = ∫ t in (0 : ℝ)..a, p * (p - 1) * (a - t) * t ^ (p - 2) := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (p - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcongr : Set.EqOn (fun t : ℝ => (a - t) * t ^ (p - 2))
      (fun t : ℝ => a * t ^ (p - 2) - t ^ (p - 1)) (Set.uIoc 0 a) := by
    intro t ht
    have ht0 : 0 < t := by
      have h := ht
      rw [Set.uIoc_of_le ha] at h
      exact h.1
    change (a - t) * t ^ (p - 2) = a * t ^ (p - 2) - t ^ (p - 1)
    have hpow : t * t ^ (p - 2) = t ^ (p - 1) := by
      rw [mul_comm t, ← Real.rpow_add_one ht0.ne']
      congr 1
      ring
    rw [sub_mul, hpow]
  have hint1 : IntervalIntegrable (fun t : ℝ => a * t ^ (p - 2)) volume 0 a := h1.const_mul a
  have hint2 : IntervalIntegrable (fun t : ℝ => a * t ^ (p - 2) - t ^ (p - 1)) volume 0 a :=
    hint1.sub h2
  have hEq1 : ∫ t in (0 : ℝ)..a, (a - t) * t ^ (p - 2) =
      ∫ t in (0 : ℝ)..a, (a * t ^ (p - 2) - t ^ (p - 1)) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => hcongr ht)
  have hcalc : ∫ t in (0 : ℝ)..a, p * (p - 1) * (a - t) * t ^ (p - 2) = a ^ p := by
    calc
      ∫ t in (0 : ℝ)..a, p * (p - 1) * (a - t) * t ^ (p - 2)
          = ∫ t in (0 : ℝ)..a, (p * (p - 1)) * ((a - t) * t ^ (p - 2)) := by
            apply intervalIntegral.integral_congr
            intro t _
            ring
      _ = (p * (p - 1)) * ∫ t in (0 : ℝ)..a, (a - t) * t ^ (p - 2) :=
            intervalIntegral.integral_const_mul _ _
      _ = (p * (p - 1)) * ((∫ t in (0 : ℝ)..a, a * t ^ (p - 2)) -
            (∫ t in (0 : ℝ)..a, t ^ (p - 1))) := by
            rw [hEq1, intervalIntegral.integral_sub hint1 h2]
      _ = a ^ p := by
            have hr1 : ∫ t in (0 : ℝ)..a, a * t ^ (p - 2) = a * (a ^ (p - 1) / (p - 1)) := by
              rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p - 2))]
              have hp1 : p - 2 + 1 = p - 1 := by ring
              rw [hp1]
              simp [Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
            have hr2 : ∫ t in (0 : ℝ)..a, t ^ (p - 1) = a ^ p / p := by
              rw [integral_rpow (Or.inl (by linarith : -1 < p - 1))]
              have hp1 : p - 1 + 1 = p := by ring
              rw [hp1]
              simp [Real.zero_rpow (show p ≠ 0 by linarith)]
            rw [hr1, hr2]
            have hp1ne : p - 1 ≠ 0 := by linarith
            have hpne : p ≠ 0 := by linarith
            have ha_pow : a * a ^ (p - 1) = a ^ p := by
              rcases eq_or_lt_of_le ha with h | h
              · subst a
                simp [Real.zero_rpow (show p - 1 ≠ 0 by linarith),
                  Real.zero_rpow (show p ≠ 0 by linarith)]
              · rw [mul_comm a (a ^ (p - 1)), ← Real.rpow_add_one h.ne']
                congr 1
                ring
            field_simp [hp1ne, hpne]
            ring_nf
            rw [show (-1 + p) = p - 1 by ring, mul_assoc p a (a ^ (p - 1)), ha_pow]
            ring
  exact hcalc.symm

private lemma intervalIntegrable_rpow_mul_sub (a p : ℝ) (ha : 0 ≤ a) (hp : 1 < p) :
    IntervalIntegrable (fun t : ℝ => p * (p - 1) * (a - t) * t ^ (p - 2)) volume 0 a := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (p - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint1 : IntervalIntegrable (fun t : ℝ => a * t ^ (p - 2)) volume 0 a := h1.const_mul a
  have hsub : IntervalIntegrable (fun t : ℝ => a * t ^ (p - 2) - t ^ (p - 1)) volume 0 a :=
    hint1.sub h2
  have hmul : IntervalIntegrable (fun t : ℝ => p * (p - 1) * (a * t ^ (p - 2) - t ^ (p - 1))) volume 0 a :=
    hsub.const_mul (p * (p - 1))
  refine hmul.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht0 : 0 < t := by
    have h := ht
    rw [Set.uIoc_of_le ha] at h
    exact h.1
  have hpow : t * t ^ (p - 2) = t ^ (p - 1) := by
    rw [mul_comm t, ← Real.rpow_add_one ht0.ne']
    congr 1
    ring
  have hstep : a * t ^ (p - 2) - t ^ (p - 1) = (a - t) * t ^ (p - 2) := by
    rw [sub_mul, hpow]
  rw [hstep]
  ring

private lemma lintegral_Ioc_rpow_mul_sub_eq (a p : ℝ) (ha : 0 ≤ a) (hp : 1 < p) :
    ∫⁻ r in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (p * (p - 1) * (a - r) * r ^ (p - 2)) ∂volume
      = ENNReal.ofReal (a ^ p) := by
  set f : ℝ → ℝ := fun r => p * (p - 1) * (a - r) * r ^ (p - 2) with hf
  have hint : IntervalIntegrable f volume 0 a := intervalIntegrable_rpow_mul_sub a p ha hp
  have hfint : IntegrableOn f (Set.Ioc (0 : ℝ) a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hint
  have hfnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) a)] f := by
    change ∀ᵐ r ∂volume.restrict (Set.Ioc (0 : ℝ) a), 0 ≤ f r
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro r hr
    have hr0 : 0 < r := hr.1
    have hrle : r ≤ a := hr.2
    have hpp : 0 < p * (p - 1) := by nlinarith
    have h1 : 0 ≤ a - r := sub_nonneg.mpr hrle
    have h2 : 0 ≤ r ^ (p - 2) := Real.rpow_nonneg hr0.le _
    dsimp [f]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hfint hfnn]
  have hint_eq : ∫ r in Set.Ioc (0 : ℝ) a, f r = ∫ r in (0 : ℝ)..a, f r := by
    rw [intervalIntegral.integral_of_le ha]
  rw [hint_eq, integral_rpow_mul_sub_eq a p ha hp]

private lemma lintegral_Ioc_rpow_sub_two (a p : ℝ) (ha : 0 ≤ a) (hp : 1 < p) :
    ∫⁻ r in Set.Ioc (0 : ℝ) a, ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) ∂volume
      = ENNReal.ofReal (p * a ^ (p - 1)) := by
  set f : ℝ → ℝ := fun r => p * (p - 1) * r ^ (p - 2) with hf
  have h1 : IntervalIntegrable (fun r : ℝ => r ^ (p - 2)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint : IntervalIntegrable f volume 0 a := h1.const_mul (p * (p - 1))
  have hfint : IntegrableOn f (Set.Ioc (0 : ℝ) a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hint
  have hfnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) a)] f := by
    change ∀ᵐ r ∂volume.restrict (Set.Ioc (0 : ℝ) a), 0 ≤ f r
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro r hr
    have hpp : 0 < p * (p - 1) := by nlinarith
    have h2 : 0 ≤ r ^ (p - 2) := Real.rpow_nonneg hr.1.le _
    dsimp [f]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hfint hfnn]
  have hint_eq : ∫ r in Set.Ioc (0 : ℝ) a, f r = ∫ r in (0 : ℝ)..a, f r := by
    rw [intervalIntegral.integral_of_le ha]
  rw [hint_eq]
  have hreal : ∫ r in (0 : ℝ)..a, f r = p * a ^ (p - 1) := by
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p - 2))]
    have hp1 : p - 2 + 1 = p - 1 := by ring
    rw [hp1]
    rw [Real.zero_rpow (show p - 1 ≠ 0 by linarith), sub_zero]
    have hp1ne : p - 1 ≠ 0 := by linarith
    field_simp [hp1ne]
  rw [hreal]

private lemma measurable_real_rpow_const (q : ℝ) : Measurable fun r : ℝ => r ^ q := by
  apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
  exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl hx)

private lemma lintegral_rpow_le_of_tail_real
    {a : Ω → ℝ} {g : Ω → ℝ≥0∞} (ha : Measurable a) (ha0 : ∀ ω, 0 ≤ a ω)
    (hg : Measurable g) {p : ℝ} (hp : 1 < p)
    (hkey : ∀ r : ℝ, 0 < r →
      ∫⁻ ω in {ω | r < a ω}, ENNReal.ofReal (a ω - r) ∂P
        ≤ ∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P) :
    ∫⁻ ω, ENNReal.ofReal (a ω ^ p) ∂P ≤
      ENNReal.ofReal p * ∫⁻ ω, g ω * ENNReal.ofReal (a ω ^ (p - 1)) ∂P := by
  let F : ℝ → Ω → ℝ≥0∞ := fun r ω =>
    if 0 < r ∧ r ≤ a ω then
      ENNReal.ofReal (p * (p - 1) * (a ω - r) * r ^ (p - 2))
    else 0
  have hset_prod : MeasurableSet {q : ℝ × Ω | 0 < q.1 ∧ q.1 ≤ a q.2} := by
    have hfst : Measurable fun q : ℝ × Ω => q.1 := measurable_fst
    have hsnd_a : Measurable fun q : ℝ × Ω => a q.2 := ha.comp measurable_snd
    have h1 : MeasurableSet {q : ℝ × Ω | 0 < q.1} := measurableSet_lt measurable_const hfst
    have h2 : MeasurableSet {q : ℝ × Ω | q.1 ≤ a q.2} := measurableSet_le hfst hsnd_a
    have hEq : {q : ℝ × Ω | 0 < q.1 ∧ q.1 ≤ a q.2} =
        {q : ℝ × Ω | 0 < q.1} ∩ {q : ℝ × Ω | q.1 ≤ a q.2} := by
      ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hEq]; exact h1.inter h2
  have hF_meas : AEMeasurable (Function.uncurry F) (volume.prod P) := by
    have hfst : Measurable fun q : ℝ × Ω => q.1 := measurable_fst
    have hsnd_a : Measurable fun q : ℝ × Ω => a q.2 := ha.comp measurable_snd
    have hpow : Measurable fun q : ℝ × Ω => q.1 ^ (p - 2) :=
      (measurable_real_rpow_const (p - 2)).comp hfst
    have hsub : Measurable fun q : ℝ × Ω => a q.2 - q.1 := hsnd_a.sub hfst
    have hmul : Measurable fun q : ℝ × Ω => p * (p - 1) * (a q.2 - q.1) * q.1 ^ (p - 2) := by
      have hc : Measurable fun _ : ℝ × Ω => p * (p - 1) := measurable_const
      exact (hc.mul hsub).mul hpow
    have hval : Measurable fun q : ℝ × Ω =>
        ENNReal.ofReal (p * (p - 1) * (a q.2 - q.1) * q.1 ^ (p - 2)) :=
      ENNReal.measurable_ofReal.comp hmul
    have hmain : Measurable fun q : ℝ × Ω =>
        if q ∈ {q : ℝ × Ω | 0 < q.1 ∧ q.1 ≤ a q.2} then
          ENNReal.ofReal (p * (p - 1) * (a q.2 - q.1) * q.1 ^ (p - 2)) else 0 :=
      Measurable.ite hset_prod hval measurable_const
    exact hmain.aemeasurable
  have hinner (ω : Ω) : ∫⁻ r, F r ω ∂volume = ENNReal.ofReal (a ω ^ p) := by
    have hsel : (fun r : ℝ => F r ω) =
        (Set.Ioc (0 : ℝ) (a ω)).indicator
          (fun r => ENNReal.ofReal (p * (p - 1) * (a ω - r) * r ^ (p - 2))) := by
      funext r
      simp [F, Set.indicator]
    rw [hsel, lintegral_indicator measurableSet_Ioc]
    exact lintegral_Ioc_rpow_mul_sub_eq (a ω) p (ha0 ω) hp
  have hStep1 : ∫⁻ ω, ENNReal.ofReal (a ω ^ p) ∂P = ∫⁻ r, ∫⁻ ω, F r ω ∂P ∂volume := by
    calc
      ∫⁻ ω, ENNReal.ofReal (a ω ^ p) ∂P = ∫⁻ ω, ∫⁻ r, F r ω ∂volume ∂P := by
        apply lintegral_congr; intro ω; exact (hinner ω).symm
      _ = ∫⁻ r, ∫⁻ ω, F r ω ∂P ∂volume :=
        (lintegral_lintegral_swap (μ := volume) (ν := P) (f := F) hF_meas).symm
  have hinner_le (r : ℝ) (hr : 0 < r) : ∫⁻ ω, F r ω ∂P ≤
      ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) *
        ∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P := by
    set s : Set Ω := {ω | r ≤ a ω} with hs_def
    have hs : MeasurableSet s := ha measurableSet_Ici
    have hF_ind : (fun ω => F r ω) = s.indicator
        (fun ω => ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * ENNReal.ofReal (a ω - r)) := by
      funext ω
      simp only [F, s, Set.indicator, Set.mem_ofPred_eq]
      by_cases hra : r ≤ a ω
      · rw [ite_eq_left (show 0 < r ∧ r ≤ a ω from ⟨hr, hra⟩), ite_eq_left hra]
        have hpp : 0 ≤ p * (p - 1) := by nlinarith
        have hrpow : 0 ≤ r ^ (p - 2) := Real.rpow_nonneg hr.le _
        have hsub : 0 ≤ a ω - r := sub_nonneg.mpr hra
        rw [show p * (p - 1) * (a ω - r) * r ^ (p - 2) =
            (p * (p - 1) * r ^ (p - 2)) * (a ω - r) by ring]
        rw [ENNReal.ofReal_mul (mul_nonneg hpp hrpow)]
      · rw [ite_eq_right (fun h : 0 < r ∧ r ≤ a ω => hra h.2), ite_eq_right hra]
    have hF_meas_le : AEMeasurable (fun ω => ENNReal.ofReal (a ω - r)) (P.restrict s) :=
      (ENNReal.measurable_ofReal.comp (ha.sub measurable_const)).aemeasurable.restrict
    rw [hF_ind, lintegral_indicator hs, lintegral_const_mul'' _ hF_meas_le]
    have hset_eq : ∫⁻ ω in s, ENNReal.ofReal (a ω - r) ∂P =
        ∫⁻ ω in {ω | r < a ω}, ENNReal.ofReal (a ω - r) ∂P := by
      have h1 : MeasurableSet {ω : Ω | r < a ω} := ha measurableSet_Ioi
      rw [← lintegral_indicator hs, ← lintegral_indicator h1]
      apply lintegral_congr
      intro ω
      by_cases h : r < a ω
      · rw [Set.indicator_of_mem (show ω ∈ s from le_of_lt h),
          Set.indicator_of_mem (by simpa using h)]
      · by_cases heq : r = a ω
        · rw [Set.indicator_of_mem (by simp [s, heq]),
            Set.indicator_of_notMem (by simp [heq]), heq, sub_self, ENNReal.ofReal_zero]
        · have hgt : ¬ r ≤ a ω := by
            intro hle
            exact heq (le_antisymm hle (le_of_not_gt h))
          rw [Set.indicator_of_notMem (by dsimp [s]; exact hgt),
            Set.indicator_of_notMem (by simpa using h)]
    rw [hset_eq]
    exact mul_le_mul_right (hkey r hr) _
  have hStep2 : ∫⁻ r, ∫⁻ ω, F r ω ∂P ∂volume ≤
      ∫⁻ r in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (p * (p - 1) * r ^ (p - 2))) *
          (∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_mono_ae
    filter_upwards with r
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (by simpa using hr)]
      exact hinner_le r hr
    · rw [Set.indicator_of_notMem (by simpa using hr)]
      have hzero : F r = fun _ => 0 := by
        funext ω
        dsimp [F]
        rw [ite_eq_right (fun h : 0 < r ∧ r ≤ a ω => hr h.1)]
      rw [hzero]
      simp
  have hStep3 : ∫⁻ r in Set.Ioi (0 : ℝ),
        (ENNReal.ofReal (p * (p - 1) * r ^ (p - 2))) *
          (∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P) ∂volume
      = ∫⁻ ω, g ω * ENNReal.ofReal (p * a ω ^ (p - 1)) ∂P := by
    let H : ℝ → Ω → ℝ≥0∞ := fun r ω =>
      if 0 < r ∧ r ≤ a ω then ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * g ω else 0
    have hset_prod2 : MeasurableSet {q : ℝ × Ω | 0 < q.1 ∧ q.1 ≤ a q.2} := hset_prod
    have hH_meas : AEMeasurable (Function.uncurry H) (volume.prod P) := by
      have hfst : Measurable fun q : ℝ × Ω => q.1 := measurable_fst
      have hsnd_a : Measurable fun q : ℝ × Ω => a q.2 := ha.comp measurable_snd
      have hsnd_g : Measurable fun q : ℝ × Ω => g q.2 := hg.comp measurable_snd
      have hpow : Measurable fun q : ℝ × Ω => q.1 ^ (p - 2) :=
        (measurable_real_rpow_const (p - 2)).comp hfst
      have hbase : Measurable fun q : ℝ × Ω => ENNReal.ofReal (p * (p - 1) * q.1 ^ (p - 2)) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_const).mul hpow)
      have hval : Measurable fun q : ℝ × Ω =>
          ENNReal.ofReal (p * (p - 1) * q.1 ^ (p - 2)) * g q.2 := hbase.mul hsnd_g
      have hmain : Measurable fun q : ℝ × Ω =>
          if q ∈ {q : ℝ × Ω | 0 < q.1 ∧ q.1 ≤ a q.2} then
            ENNReal.ofReal (p * (p - 1) * q.1 ^ (p - 2)) * g q.2 else 0 :=
        Measurable.ite hset_prod2 hval measurable_const
      exact hmain.aemeasurable
    have hInnerLeft : ∫⁻ r in Set.Ioi (0 : ℝ),
          (ENNReal.ofReal (p * (p - 1) * r ^ (p - 2))) *
            (∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P) ∂volume
        = ∫⁻ r, ∫⁻ ω, H r ω ∂P ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro r
      by_cases hr : 0 < r
      · rw [Set.indicator_of_mem (by simpa using hr)]
        set s : Set Ω := {ω | r ≤ a ω} with hs_def
        have hs : MeasurableSet s := ha measurableSet_Ici
        have hH_ind : (fun ω => H r ω) = s.indicator
            (fun ω => ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * g ω) := by
          funext ω
          simp only [H, s, Set.indicator, Set.mem_ofPred_eq]
          by_cases hra : r ≤ a ω
          · rw [ite_eq_left (show 0 < r ∧ r ≤ a ω from ⟨hr, hra⟩), ite_eq_left hra]
          · rw [ite_eq_right (fun h : 0 < r ∧ r ≤ a ω => hra h.2), ite_eq_right hra]
        rw [hH_ind, lintegral_indicator hs,
          lintegral_const_mul'' _ hg.aemeasurable.restrict]
      · rw [Set.indicator_of_notMem (by simpa using hr)]
        have hzero : (fun ω => H r ω) = fun _ => 0 := by
          funext ω
          dsimp [H]
          rw [ite_eq_right (fun h : 0 < r ∧ r ≤ a ω => hr h.1)]
        rw [hzero]
        simp
    rw [hInnerLeft]
    rw [lintegral_lintegral_swap (μ := volume) (ν := P) (f := H) hH_meas]
    apply lintegral_congr
    intro ω
    have hH_ind : (fun r => H r ω) =
        (Set.Ioc (0 : ℝ) (a ω)).indicator
          (fun r => ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)) * g ω) := by
      funext r
      simp [H, Set.indicator]
    rw [hH_ind, lintegral_indicator measurableSet_Ioc]
    have hfac_meas : AEMeasurable (fun r : ℝ => ENNReal.ofReal (p * (p - 1) * r ^ (p - 2)))
        (volume.restrict (Set.Ioc (0 : ℝ) (a ω))) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.mul measurable_const).mul
          (measurable_real_rpow_const (p - 2) |>.comp measurable_id))).aemeasurable.restrict
    rw [lintegral_mul_const'' (g ω) hfac_meas]
    rw [lintegral_Ioc_rpow_sub_two (a ω) p (ha0 ω) hp]
    rw [mul_comm]
  rw [hStep1]
  calc
    ∫⁻ r, ∫⁻ ω, F r ω ∂P ∂volume
        ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (p * (p - 1) * r ^ (p - 2))) *
              (∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P) ∂volume := hStep2
    _ = ∫⁻ ω, g ω * ENNReal.ofReal (p * a ω ^ (p - 1)) ∂P := hStep3
    _ = ENNReal.ofReal p * ∫⁻ ω, g ω * ENNReal.ofReal (a ω ^ (p - 1)) ∂P := by
      rw [← lintegral_const_mul'' (ENNReal.ofReal p)]
      · apply lintegral_congr
        intro ω
        rw [ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ p)]
        ring
      · exact (hg.mul (ENNReal.measurable_ofReal.comp
          ((measurable_real_rpow_const (p - 1)).comp ha))).aemeasurable

private lemma eLpNorm_integral_le_of_tail_real_bounded
    {a : Ω → ℝ} {g : Ω → ℝ≥0∞}
    (ha : Measurable a) (ha0 : ∀ ω, 0 ≤ a ω) (hbdd : ∃ C : ℝ, ∀ ω, a ω ≤ C)
    (hg : Measurable g) {p : ℝ} (hp : 1 < p)
    (hkey : ∀ r : ℝ, 0 < r →
      ∫⁻ ω in {ω | r < a ω}, ENNReal.ofReal (a ω - r) ∂P
        ≤ ∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P) :
    (∫⁻ ω, ENNReal.ofReal (a ω ^ p) ∂P) ^ (1 / p) ≤
      ENNReal.ofReal p * (∫⁻ ω, g ω ^ p ∂P) ^ (1 / p) := by
  let I := ∫⁻ ω, ENNReal.ofReal (a ω ^ p) ∂P
  let G := ∫⁻ ω, g ω ^ p ∂P
  let J := ∫⁻ ω, g ω * ENNReal.ofReal (a ω ^ (p - 1)) ∂P
  change I ^ (1 / p) ≤ ENNReal.ofReal p * G ^ (1 / p)
  have h1 : I ≤ ENNReal.ofReal p * J :=
    lintegral_rpow_le_of_tail_real ha ha0 hg hp hkey
  -- boundedness of I
  have hItop : I ≠ ∞ := by
    obtain ⟨C, hC⟩ := hbdd
    let C' : ℝ := max C 0
    have hC' : 0 ≤ C' := le_max_right _ _
    have hle : ∀ ω, ENNReal.ofReal (a ω ^ p) ≤ ENNReal.ofReal (C' ^ p) := by
      intro ω
      apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow (ha0 ω) ((hC ω).trans (le_max_left _ _)) (by linarith : (0 : ℝ) ≤ p)
    have hIlt : I < ∞ := by
      calc
        I ≤ ∫⁻ _, ENNReal.ofReal (C' ^ p) ∂P := lintegral_mono hle
        _ = ENNReal.ofReal (C' ^ p) * P Set.univ := lintegral_const _
        _ = ENNReal.ofReal (C' ^ p) := by simp
        _ < ∞ := ENNReal.ofReal_lt_top
    exact hIlt.ne
  -- Holder
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    dsimp [q]
    field_simp [hp0, hp1]
    ring
  have hqpos : 0 < q := by
    dsimp [q]
    exact div_pos (by linarith) (by linarith)
  have hpow_meas : Measurable fun ω => g ω * ENNReal.ofReal (a ω ^ (p - 1)) :=
    hg.mul (ENNReal.measurable_ofReal.comp ((measurable_real_rpow_const (p - 1)).comp ha))
  have hpowright_meas : Measurable fun ω => ENNReal.ofReal (a ω ^ (p - 1)) :=
    ENNReal.measurable_ofReal.comp ((measurable_real_rpow_const (p - 1)).comp ha)
  have hHolder : J ≤ G ^ (1 / p) * I ^ (1 / q) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq hg.aemeasurable hpowright_meas.aemeasurable
    -- Need rewrite (∫ ofReal(a^(p-1))^q) to I
    have hq_eq : ∫⁻ ω, (ENNReal.ofReal (a ω ^ (p - 1))) ^ q ∂P = I := by
      apply lintegral_congr
      intro ω
      have haω : 0 ≤ a ω := ha0 ω
      have hpow1 : 0 ≤ a ω ^ (p - 1) := Real.rpow_nonneg haω _
      rw [ENNReal.ofReal_rpow_of_nonneg hpow1 hqpos.le]
      congr 1
      rw [← Real.rpow_mul haω]
      have hmul : (p - 1) * q = p := hpq.sub_one_mul_conj
      rw [hmul]
    simpa only [J, G, Pi.mul_apply, hq_eq] using h
  -- multiply
  have hcomb : I ≤ ENNReal.ofReal p * (G ^ (1 / p) * I ^ (1 / q)) :=
    h1.trans (mul_le_mul_right hHolder _)
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr (by linarith : 0 < p))]; simp
  have hI1q_pos : 0 < I ^ (1 / q) :=
    ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hItop
  have hsplit : I ^ (1 / p) * I ^ (1 / q) = I := by
    rw [← ENNReal.rpow_add _ _ hI0 hItop, one_div, one_div, hpq.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  have h4 : I ^ (1 / p) * I ^ (1 / q) ≤
      (ENNReal.ofReal p * G ^ (1 / p)) * I ^ (1 / q) := by
    rw [hsplit]
    simpa only [mul_assoc] using hcomb
  have h5 : I ^ (1 / p) ≤ ENNReal.ofReal p * G ^ (1 / p) :=
    (ENNReal.mul_le_mul_iff_left hI1q_pos.ne' (ENNReal.rpow_ne_top_of_nonneg
      (one_div_nonneg.mpr hqpos.le) hItop)).1 h4
  exact h5

omit [IsProbabilityMeasure P] in
private lemma node_uniformIntegrable_posPart {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ (f i ω)⁺) 1 P := by
  have hle : ∀ i ω, ‖(f i ω)⁺‖ ≤ ‖f i ω‖ := by
    intro i ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : 0 ≤ f i ω
    · rw [posPart_eq_self.mpr hx, abs_of_nonneg hx]
    · rw [posPart_eq_zero.mpr (le_of_not_ge hx), abs_zero]
      positivity
  have hmeas : ∀ i, AEStronglyMeasurable (fun ω ↦ (f i ω)⁺) P := fun i =>
    continuous_posPart.comp_aestronglyMeasurable (hf.aestronglyMeasurable i)
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hf.1 ε hε
    refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
    exact (eLpNorm_mono_ae (hmeas i).restrict
      (Filter.Eventually.of_forall fun ω ↦ hle i ω)).trans (h i s hs)
  · obtain ⟨C, hC⟩ := hf.2
    refine ⟨C, fun i ↦ ?_⟩
    exact (eLpNorm_mono (hmeas i) (hle i)).trans (hC i)

omit [IsProbabilityMeasure P] in
omit [IsProbabilityMeasure P] in
private lemma node_uniformIntegrable_neg {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ -f i ω) 1 P := by
  refine ⟨hf.1.neg, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨C, fun i ↦ ?_⟩
  change eLpNorm (-(f i)) 1 P ≤ (C : ℝ≥0∞)
  rw [eLpNorm_neg]
  exact hC i

private lemma node_tendsto_condExp_atTop_rat
    {f : Ω → ℝ} (hf : Integrable f P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsRightContinuousCondExpProcess 𝓕 P f M) {ξ : Ω → ℝ} (hξint : Integrable ξ P)
    (hξ : ∀ q : ℚ≥0, M (q : ℝ≥0) =ᵐ[P] P[ξ | 𝓕 (q : ℝ≥0)]) :
    P[ξ | ⨆ t : ℝ≥0, 𝓕 t] =ᵐ[P] P[f | ⨆ t : ℝ≥0, 𝓕 t] := by
  let 𝓕Q : Filtration ℚ≥0 m :=
    { seq := fun q ↦ 𝓕 (q : ℝ≥0)
      mono' := fun i j hij A hA ↦ 𝓕.mono (NNRat.cast_le.2 hij) A hA
      le' := fun q A hA ↦ 𝓕.le (q : ℝ≥0) A hA }
  have hsup_eq : (⨆ q : ℚ≥0, 𝓕Q q) = ⨆ t : ℝ≥0, 𝓕 t := by
    refine le_antisymm (iSup_le fun q ↦ le_iSup (fun t : ℝ≥0 ↦ 𝓕 t) (q : ℝ≥0)) ?_
    refine iSup_le fun t ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htq : t ≤ (((n : ℚ≥0) : ℝ≥0)) := le_of_lt (by exact_mod_cast hn)
    exact (𝓕.mono htq) |>.trans (le_iSup (fun q : ℚ≥0 ↦ 𝓕Q q) (n : ℚ≥0))
  have hlimξ := (Kallenberg.tendsto_condExp_atTop (P := P) 𝓕Q hξint).1
  have hlimf := (Kallenberg.tendsto_condExp_atTop (P := P) 𝓕Q hf).1
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, (P[ξ | 𝓕 (q : ℝ≥0)]) ω = (P[f | 𝓕 (q : ℝ≥0)]) ω :=
    ae_all_iff.2 fun q ↦ by
      filter_upwards [hξ q, hM.version (q : ℝ≥0)] with ω h1 h2
      exact (h1.symm.trans h2)
  have hlimsup := hlimξ
  have hlimsupf := hlimf
  rw [hsup_eq] at hlimsup hlimsupf
  filter_upwards [hlimsup, hlimsupf, hrat] with ω h1 h2 hq
  have hev : ∀ᶠ q : ℚ≥0 in atTop, (P[ξ | 𝓕Q q]) ω = (P[f | 𝓕Q q]) ω := by
    filter_upwards [eventually_atTop.2 ⟨0, fun q _ => hq q⟩] with q hqq
    simpa [𝓕Q] using hqq
  exact tendsto_nhds_unique (h1.congr' hev) h2

private lemma node_condExp_stoppedValueWithTop
    (h𝓕 : 𝓕.IsCompleteFor P) [𝓕.IsRightContinuous] {f : Ω → ℝ} (hf : Integrable f P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsRightContinuousCondExpProcess 𝓕 P f M) :
    ∃ ξ : Ω → ℝ, Integrable ξ P ∧
      (∀ {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ),
        stoppedValueWithTop M ξ σ =ᵐ[P] P[ξ | hσ.ambientSpace]) ∧
      ∀ (B : Set Ω), MeasurableSet[⨆ t : ℝ≥0, 𝓕 t] B →
        ∀ {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ),
          MeasurableSet[hσ.ambientSpace] B →
          ∫ ω in B, stoppedValueWithTop M ξ σ ω ∂P = ∫ ω in B, f ω ∂P := by
  classical
  obtain ⟨M', hM'⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) h𝓕 hf).1
  have hM_mart : Martingale M 𝓕 P :=
    ((exists_isRightContinuousCondExpProcess_and_unique (P := P) h𝓕 hf).2 M M' hM hM').1
  have hui : UniformIntegrable M 1 P := by
    have hTF := Kallenberg.martingale_uniformIntegrable_tfae hM_mart
    have hB : ∃ ξ : Ω → ℝ, Integrable ξ P ∧ ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := ⟨f, hf, hM.version⟩
    exact (hTF.1.out 2 1).mp hB
  have hUIpos : UniformIntegrable (fun t ω ↦ (M t ω)⁺) 1 P :=
    node_uniformIntegrable_posPart hui
  have hUInegPos : UniformIntegrable (fun t ω ↦ ((-M) t ω)⁺) 1 P :=
    node_uniformIntegrable_posPart (node_uniformIntegrable_neg hui)
  have hrc_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 ↦ M t ω := hM.isRightContinuous
  have hrc_neg_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 ↦ (-M) t ω :=
    hrc_ae.mono fun ω hω ↦ by
      simpa [Function.comp_def] using hω.continuous_comp continuous_neg
  have hT := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hM_mart.submartingale hrc_ae
  have hTneg := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hM_mart.neg.submartingale hrc_neg_ae
  obtain ⟨ξ, hξint, hξtend, hξsample⟩ := (hT.out 1 2).mp hUIpos
  obtain ⟨η, hηint, hηtend, hηsample⟩ := (hTneg.out 1 2).mp hUInegPos
  have hηeq : η =ᵐ[P] fun ω ↦ -ξ ω := by
    filter_upwards [hξtend, hηtend] with ω h1 h2
    have h2' : Tendsto (fun t : ℝ≥0 ↦ -M t ω) atTop (𝓝 (η ω)) := by
      simpa using h2
    exact tendsto_nhds_unique h2' h1.neg
  have htop : IsStoppingTime 𝓕 (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) := by
    intro t
    have hset : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact WithTop.not_top_le_coe t
    rw [hset]
    exact @MeasurableSet.empty Ω (𝓕 t)
  have htop_val : stoppedValueWithTop M ξ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) = ξ := by
    funext ω; simp [stoppedValueWithTop]
  have htop_val_neg : stoppedValueWithTop (-M) η (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) = η := by
    funext ω; simp [stoppedValueWithTop]
  have hEq : ∀ {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ),
      stoppedValueWithTop M ξ σ =ᵐ[P] P[ξ | hσ.ambientSpace] := by
    intro σ hσ
    have hmin_val : stoppedValueWithTop M ξ (fun ω ↦ min (σ ω) (⊤ : WithTop ℝ≥0)) =
        stoppedValueWithTop M ξ σ := by
      funext ω; simp [stoppedValueWithTop]
    have hmin_val_neg : stoppedValueWithTop (-M) η (fun ω ↦ min (σ ω) (⊤ : WithTop ℝ≥0)) =
        stoppedValueWithTop (-M) η σ := by
      funext ω; simp [stoppedValueWithTop]
    have hle : stoppedValueWithTop M ξ σ ≤ᵐ[P] P[ξ | hσ.ambientSpace] := by
      have h := (hξsample σ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) hσ htop).2
      rw [htop_val, hmin_val] at h
      exact h
    have hrev_le : stoppedValueWithTop (-M) η σ ≤ᵐ[P] P[η | hσ.ambientSpace] := by
      have h := (hηsample σ (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) hσ htop).2
      rw [htop_val_neg, hmin_val_neg] at h
      exact h
    have hneg_eq : stoppedValueWithTop (-M) η σ =ᵐ[P]
        fun ω ↦ - stoppedValueWithTop M ξ σ ω := by
      filter_upwards [hηeq] with ω hω
      cases hσval : σ ω with
      | top => simp [stoppedValueWithTop, hσval, hω]
      | coe t =>
        simp only [stoppedValueWithTop, hσval, WithTop.map_coe, WithTop.untopD_coe]
        rfl
    have hge : P[ξ | hσ.ambientSpace] ≤ᵐ[P] stoppedValueWithTop M ξ σ := by
      have h3' : P[fun ω ↦ -ξ ω | hσ.ambientSpace] =ᵐ[P]
          fun ω ↦ -P[ξ | hσ.ambientSpace] ω := by
        change P[-ξ | hσ.ambientSpace] =ᵐ[P] (-P[ξ | hσ.ambientSpace] : Ω → ℝ)
        exact condExp_neg (μ := P) ξ hσ.ambientSpace
      filter_upwards [hrev_le, hneg_eq, condExp_congr_ae (μ := P) (m := hσ.ambientSpace) hηeq, h3']
        with ω h1 h2 h3 h4
      rw [h2] at h1
      rw [h3, h4] at h1
      linarith
    exact (hge.antisymm hle).symm
  -- relation between P[ξ | F_inf] and P[f | F_inf]
  have hξcond_const : ∀ q : ℚ≥0, M (q : ℝ≥0) =ᵐ[P] P[ξ | 𝓕 (q : ℝ≥0)] := by
    intro q
    have hconst : IsStoppingTime 𝓕 (fun _ : Ω ↦ ((q : ℝ≥0) : WithTop ℝ≥0)) :=
      isStoppingTime_const 𝓕 (q : ℝ≥0)
    have hamb : hconst.ambientSpace = 𝓕 (q : ℝ≥0) := by
      obtain ⟨h, hh⟩ := Kallenberg.ambientSpace_const 𝓕 (q : ℝ≥0)
      have hEh : h = hconst := Subsingleton.elim _ _
      rwa [hEh] at hh
    have hstop_val : stoppedValueWithTop M ξ (fun _ : Ω ↦ ((q : ℝ≥0) : WithTop ℝ≥0)) = M (q : ℝ≥0) := by
      funext ω
      simp only [stoppedValueWithTop, WithTop.map_coe, WithTop.untopD_coe]
    have h := hEq hconst
    rw [hstop_val, hamb] at h
    exact h
  have hξf := node_tendsto_condExp_atTop_rat (P := P) hf hM hξint hξcond_const
  refine ⟨ξ, hξint, hEq, fun B hBinf σ hσ hBamb ↦ ?_⟩
  have hle_amb : hσ.ambientSpace ≤ m := fun A hA ↦ hA.1
  have hle_sup : (⨆ t : ℝ≥0, 𝓕 t) ≤ m := iSup_le fun t ↦ 𝓕.le t
  calc
    ∫ ω in B, stoppedValueWithTop M ξ σ ω ∂P
        = ∫ ω in B, P[ξ | hσ.ambientSpace] ω ∂P := by
          apply setIntegral_congr_ae hBamb.1
          filter_upwards [hEq hσ] with ω hω _
          exact hω
    _ = ∫ ω in B, ξ ω ∂P := setIntegral_condExp (μ := P) hle_amb hξint hBamb
    _ = ∫ ω in B, P[ξ | ⨆ t : ℝ≥0, 𝓕 t] ω ∂P := by
          rw [setIntegral_condExp (μ := P) hle_sup hξint hBinf]
    _ = ∫ ω in B, P[f | ⨆ t : ℝ≥0, 𝓕 t] ω ∂P := by
          apply setIntegral_congr_ae (hle_sup B hBinf)
          filter_upwards [hξf] with ω hω _
          exact hω
    _ = ∫ ω in B, f ω ∂P := by
          rw [setIntegral_condExp (μ := P) hle_sup hf hBinf]

private lemma node_terminalValue_eq_iSup_rat {A : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone fun t ↦ A t ω) :
    terminalValue A = fun ω => ⨆ q : ℚ≥0, ENNReal.ofReal (A (q : ℝ≥0) ω) := by
  funext ω
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have htq : t ≤ (((n : ℚ≥0) : ℝ≥0)) := le_of_lt (by exact_mod_cast hn)
    exact (ENNReal.ofReal_le_ofReal (hmono ω htq)).trans
      (le_iSup (fun q : ℚ≥0 => ENNReal.ofReal (A (q : ℝ≥0) ω)) (n : ℚ≥0))
  · exact iSup_le fun q => le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) (q : ℝ≥0)

private lemma node_measurable_terminalValue {A : ℝ≥0 → Ω → ℝ} (hAd : Adapted 𝓕 A)
    (hmono : ∀ ω, Monotone fun t ↦ A t ω) : Measurable (terminalValue A) := by
  rw [node_terminalValue_eq_iSup_rat (A := A) hmono]
  refine Measurable.iSup fun q : ℚ≥0 => ?_
  exact (ENNReal.measurable_ofReal.comp (hAd (q : ℝ≥0))).mono (𝓕.le (q : ℝ≥0)) (le_refl _)

omit [IsProbabilityMeasure P] in
private lemma node_integrable_toReal_terminalValue {A : ℝ≥0 → Ω → ℝ} (hAd : Adapted 𝓕 A)
    (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hint : HasIntegrableLimit P A) :
    Integrable (fun ω => (terminalValue A ω).toReal) P := by
  have hTV_meas : Measurable (terminalValue A) := node_measurable_terminalValue hAd hmono
  have hAmeas : Measurable fun ω => (terminalValue A ω).toReal := hTV_meas.ennreal_toReal
  refine ⟨hAmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hfin : ∀ᵐ ω ∂P, terminalValue A ω ≠ ∞ :=
    (ae_lt_top hTV_meas (ne_of_lt hint)).mono fun ω hω => ne_of_lt hω
  have hEq : ∀ᵐ ω ∂P, ‖(fun ω => (terminalValue A ω).toReal) ω‖ₑ = terminalValue A ω := by
    filter_upwards [hfin] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω]
  calc
    ∫⁻ ω, ‖(fun ω => (terminalValue A ω).toReal) ω‖ₑ ∂P
        = ∫⁻ ω, terminalValue A ω ∂P := lintegral_congr_ae hEq
    _ < ∞ := hint

private lemma node_measurableSet_ambientSpace_lt_top {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} := by
  have hEq : {ω | τ ω < ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      cases hτval : τ ω with
      | top => simp [hτval] at h
      | coe a =>
        refine ⟨⌈a⌉₊, ?_⟩
        exact WithTop.coe_le_coe.mpr (Nat.le_ceil a)
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_top (n : ℝ≥0))
  rw [hEq]
  refine MeasurableSet.iUnion fun n => ?_
  refine ⟨hτ.measurableSet_le (n : ℝ≥0) |> fun h => 𝓕.le _ _ h, fun t => ?_⟩
  have hset : {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      {ω | τ ω ≤ ((min (n : ℝ≥0) t : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [WithTop.coe_min]
    constructor
    · rintro ⟨h1, h2⟩
      exact le_min h1 h2
    · intro h
      exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  rw [hset]
  exact 𝓕.mono (min_le_right _ _) _ (hτ (min (n : ℝ≥0) t))

private lemma node_measurableSet_iSup_lt_top {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[⨆ t : ℝ≥0, 𝓕 t] {ω | τ ω < ⊤} := by
  have hEq : {ω | τ ω < ⊤} = ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      cases hτval : τ ω with
      | top => simp [hτval] at h
      | coe a =>
        refine ⟨⌈a⌉₊, ?_⟩
        exact WithTop.coe_le_coe.mpr (Nat.le_ceil a)
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_top (n : ℝ≥0))
  rw [hEq]
  refine MeasurableSet.iUnion fun n => ?_
  exact (le_iSup (fun t : ℝ≥0 => 𝓕 t) (n : ℝ≥0)) _ (hτ.measurableSet_le (n : ℝ≥0))

private lemma node_measurableSet_ambientSpace_of_filtration_zero {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {B : Set Ω} (hB : MeasurableSet[𝓕 0] B) :
    MeasurableSet[hτ.ambientSpace] B := by
  refine ⟨𝓕.le 0 B hB, fun t => ?_⟩
  exact (𝓕.mono zero_le B hB).inter (hτ t)

private lemma node_debut_set_eq {A : ℝ≥0 → Ω → ℝ} {r : ℝ} (ω : Ω) :
    let S : Set (WithTop ℝ≥0) := (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | r < A t ω}
    debut {p : ℝ≥0 × Ω | r < A p.1 p.2} ω = sInf S := rfl

private lemma node_debut_lt_iff {A : ℝ≥0 → Ω → ℝ} {r : ℝ} (ω : Ω) {t : ℝ≥0} :
    debut {p : ℝ≥0 × Ω | r < A p.1 p.2} ω < (t : WithTop ℝ≥0) ↔
      ∃ s : ℝ≥0, s < t ∧ r < A s ω := by
  let S0 : Set ℝ≥0 := {s : ℝ≥0 | r < A s ω}
  let S : Set (WithTop ℝ≥0) := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' S0
  have hσ : debut {p : ℝ≥0 × Ω | r < A p.1 p.2} ω = sInf S := rfl
  rw [hσ]
  constructor
  · intro hlt
    have hSne : S.Nonempty := by
      by_contra hne
      have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, sInf_empty] at hlt
      exact not_lt_of_ge le_top hlt
    obtain ⟨x, hxS⟩ := hSne
    rcases hxS with ⟨s, hs0, rfl⟩
    have hsne : S0.Nonempty := ⟨s, hs0⟩
    have hcoe : sInf S = ((sInf S0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_sInf' hsne (OrderBot.bddBelow S0)]
    rw [hcoe] at hlt
    have hsinf_lt : sInf S0 < t := WithTop.coe_lt_coe.mp hlt
    have hex : ∃ b ∈ S0, b < t := by
      by_contra hno
      push Not at hno
      exact not_lt_of_ge (le_csInf hsne hno) hsinf_lt
    obtain ⟨b, hb0, hbt⟩ := hex
    exact ⟨b, hbt, hb0⟩
  · rintro ⟨s, hst, hrs⟩
    have hmem : (s : WithTop ℝ≥0) ∈ S := ⟨s, hrs, rfl⟩
    exact (csInf_le (OrderBot.bddBelow S) hmem).trans_lt (WithTop.coe_lt_coe.mpr hst)

private lemma node_debut_lt_top_iff {A : ℝ≥0 → Ω → ℝ} {r : ℝ} (ω : Ω) :
    debut {p : ℝ≥0 × Ω | r < A p.1 p.2} ω < ⊤ ↔ ∃ s : ℝ≥0, r < A s ω := by
  let S0 : Set ℝ≥0 := {s : ℝ≥0 | r < A s ω}
  let S : Set (WithTop ℝ≥0) := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' S0
  have hσ : debut {p : ℝ≥0 × Ω | r < A p.1 p.2} ω = sInf S := rfl
  rw [hσ]
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra hne
      have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, sInf_empty] at h
      exact lt_irrefl _ h
    obtain ⟨x, hxS⟩ := hne
    rcases hxS with ⟨s, hs0, rfl⟩
    exact ⟨s, hs0⟩
  · rintro ⟨s, hrs⟩
    have hmem : (s : WithTop ℝ≥0) ∈ S := ⟨s, hrs, rfl⟩
    exact (csInf_le (OrderBot.bddBelow S) hmem).trans_lt (WithTop.coe_lt_top s)

private lemma node_isStoppingTime_hitting_gt_of_leftContinuous
    [𝓕.IsRightContinuous] {A : ℝ≥0 → Ω → ℝ} (hAd : Adapted 𝓕 A)
    (h0 : ∀ ω, A 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω) {r : ℝ} (hr : 0 < r) :
    let σ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | r < A p.1 p.2}
    IsStoppingTime 𝓕 σ ∧ (∀ ω, σ ω < ⊤ → A (WithTop.untopD 0 (σ ω)) ω ≤ r) ∧
      (∀ ω, σ ω < ⊤ ↔ ∃ t : ℝ≥0, r < A t ω) := by
  intro σ
  have hweak : IsWeaklyOptional 𝓕 σ := by
    intro t ht
    let Q : Set ℚ := {q : ℚ | 0 ≤ q ∧ 0 < Real.toNNReal q ∧ Real.toNNReal q < t}
    have hset : {ω | σ ω < (t : WithTop ℝ≥0)} =
        ⋃ q : Q, {ω | r < A (Real.toNNReal q.1) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hω
        obtain ⟨s, hst, hrs⟩ := (node_debut_lt_iff (A := A) (r := r) ω (t := t)).mp hω
        have hs0 : 0 < s := by
          rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h | h
          · rw [← h, h0 ω] at hrs
            exact absurd hrs (not_lt_of_ge hr.le)
          · exact h
        obtain ⟨q, hq0, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn s t).mp hst
        refine ⟨⟨q, hq0, ?_, hq2⟩, ?_⟩
        · exact lt_trans hs0 hq1
        · exact lt_of_lt_of_le hrs (hmono ω hq1.le)
      · rintro ⟨q, hrq⟩
        exact (node_debut_lt_iff (A := A) (r := r) ω (t := t)).mpr
          ⟨Real.toNNReal q.1, q.2.2.2, hrq⟩
    rw [hset]
    refine MeasurableSet.iUnion fun q => ?_
    have hqmeas : MeasurableSet[𝓕 (Real.toNNReal q.1)] {ω | r < A (Real.toNNReal q.1) ω} :=
      (hAd (Real.toNNReal q.1)) (measurableSet_Ioi (a := r))
    exact 𝓕.mono q.2.2.2.le _ hqmeas
  have hstop_right : IsStoppingTime 𝓕.rightCont σ :=
    (Kallenberg.isWeaklyOptional_iff (𝓕 := 𝓕) (τ := σ)).mp hweak
  have hstop : IsStoppingTime 𝓕 σ := by
    rw [show 𝓕.rightCont = 𝓕 from Filtration.IsRightContinuous.eq] at hstop_right
    exact hstop_right
  refine ⟨hstop, ?_, ?_⟩
  · intro ω hfin
    obtain ⟨t, hσt⟩ : ∃ t : ℝ≥0, σ ω = (t : WithTop ℝ≥0) := by
      cases hσval : σ ω with
      | top => simp [hσval] at hfin
      | coe t => exact ⟨t, rfl⟩
    show A (WithTop.untopD 0 (σ ω)) ω ≤ r
    rw [hσt]
    simp only [WithTop.untopD_coe]
    by_contra hgt
    have hAr : r < A t ω := lt_of_not_ge hgt
    have hcont := hlc ω t
    have hε : 0 < A t ω - r := sub_pos.mpr hAr
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (A t ω - r) hε
    have htpos : 0 < t := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h | h
      · rw [← h, h0 ω] at hAr
        exact absurd hAr (not_lt_of_ge hr.le)
      · exact h
    let e : ℝ := min (δ / 2) ((t : ℝ) / 2)
    have he_pos : 0 < e := lt_min (by positivity) (by positivity)
    have he_le : e ≤ (t : ℝ) / 2 := min_le_right _ _
    let s : ℝ≥0 := Real.toNNReal ((t : ℝ) - e)
    have hs_cast : (s : ℝ) = (t : ℝ) - e := by
      change (Real.toNNReal ((t : ℝ) - e) : ℝ) = _
      rw [Real.coe_toNNReal _ (by linarith)]
    have hs_lt : s < t := by
      rw [← NNReal.coe_lt_coe]
      rw [hs_cast]
      linarith
    have hs_mem : s ∈ Set.Iio t := hs_lt
    have hs_dist : dist s t < δ := by
      rw [NNReal.dist_eq, hs_cast]
      have habs : |(t : ℝ) - e - t| = e := by
        rw [show (t : ℝ) - e - t = -e by ring, abs_neg, abs_of_pos he_pos]
      rw [habs]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hclose := hball hs_mem hs_dist
    rw [Real.dist_eq] at hclose
    have hgt_r : r < A s ω := by
      have h1 : |A s ω - A t ω| < A t ω - r := hclose
      have h2 := (abs_lt.mp h1).1
      linarith
    have hle_σs : σ ω ≤ (s : WithTop ℝ≥0) := by
      have hmem : (s : WithTop ℝ≥0) ∈
          (fun u : ℝ≥0 => (u : WithTop ℝ≥0)) '' {u : ℝ≥0 | r < A u ω} := ⟨s, hgt_r, rfl⟩
      exact csInf_le (OrderBot.bddBelow _) hmem
    rw [hσt] at hle_σs
    exact not_lt_of_ge (WithTop.coe_le_coe.mp hle_σs) hs_lt
  · intro ω
    exact node_debut_lt_top_iff (A := A) (r := r) ω

private lemma node_tail_ineq_left_of_regular
    [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (h0 : ∀ ω, A 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω)
    (hint : HasIntegrableLimit P A)
    {ζ : Ω → ℝ} (hζ : Integrable ζ P) (hζ0 : ∀ᵐ ω ∂P, 0 ≤ ζ ω)
    {M Z : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M)
    (hZ : IsRightContinuousCondExpProcess 𝓕 P ζ Z)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω in {ω | r < (terminalValue A ω).toReal},
        ENNReal.ofReal ((terminalValue A ω).toReal - r) ∂P
      ≤ ∫⁻ ω in {ω | r ≤ (terminalValue A ω).toReal}, ENNReal.ofReal (ζ ω) ∂P := by
  have hAd : Adapted 𝓕 A := hpred.stronglyAdapted.adapted
  have hTV_meas : Measurable (terminalValue A) := node_measurable_terminalValue hAd hmono
  let a : Ω → ℝ := fun ω => (terminalValue A ω).toReal
  have ha_meas : Measurable a := hTV_meas.ennreal_toReal
  have ha_nonneg : ∀ ω, 0 ≤ a ω := fun _ => ENNReal.toReal_nonneg
  have hfin : ∀ᵐ ω ∂P, terminalValue A ω ≠ ∞ :=
    (ae_lt_top hTV_meas (ne_of_lt hint)).mono fun ω hω => ne_of_lt hω
  have hAinf_int : Integrable a P := node_integrable_toReal_terminalValue hAd hmono hint
  let σ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | r < A p.1 p.2}
  obtain ⟨hσ_stop, hσ_val, hσ_fin_iff⟩ :=
    node_isStoppingTime_hitting_gt_of_leftContinuous (𝓕 := 𝓕) (A := A) hAd h0 hmono hlc hr
  have hσ_stop' : IsStoppingTime 𝓕 σ := by simpa [σ] using hσ_stop
  have hσ_val' : ∀ ω, σ ω < ⊤ → A (WithTop.untopD 0 (σ ω)) ω ≤ r := by
    intro ω hω; simpa [σ] using hσ_val ω hω
  have hσ_fin_iff' : ∀ ω, σ ω < ⊤ ↔ ∃ t : ℝ≥0, r < A t ω := by
    intro ω; simpa [σ] using hσ_fin_iff ω
  let Gfin : Set Ω := {ω | terminalValue A ω ≠ ∞}
  have hGfin0 : P Gfinᶜ = 0 := by
    have h : P {ω | ¬ terminalValue A ω ≠ ∞} = 0 := ae_iff.mp hfin
    have hEq : Gfinᶜ = {ω | ¬ terminalValue A ω ≠ ∞} := by
      ext ω; simp [Gfin]
    rw [hEq]; exact h
  have hGfin_meas0 : MeasurableSet[𝓕 0] Gfin := by
    have hc : MeasurableSet[𝓕 0] Gfinᶜ := h𝓕.measurableSet_of_null 0 _ hGfin0
    simpa using hc.compl
  let B : Set Ω := {ω | r < a ω}
  have hBmeas : MeasurableSet B := ha_meas measurableSet_Ioi
  have hB_eq : B = {ω | σ ω < ⊤} ∩ Gfin := by
    ext ω
    constructor
    · intro hω
      have hωa : r < a ω := hω
      have hfinω : terminalValue A ω ≠ ∞ := by
        intro htop
        have : a ω = 0 := by simp [a, htop]
        rw [this] at hωa
        exact not_lt_of_ge hr.le hωa
      have hof : ENNReal.ofReal r < terminalValue A ω := by
        have hapos : 0 < a ω := lt_trans hr hωa
        rw [show terminalValue A ω = ENNReal.ofReal (a ω) from (ENNReal.ofReal_toReal hfinω).symm]
        exact (ENNReal.ofReal_lt_ofReal_iff hapos).mpr hωa
      have hlt : ENNReal.ofReal r < ⨆ q : ℚ≥0, ENNReal.ofReal (A (q : ℝ≥0) ω) := by
        have hfun := congrFun (node_terminalValue_eq_iSup_rat (A := A) hmono) ω
        rw [← hfun]
        exact hof
      obtain ⟨q, hq⟩ := lt_iSup_iff.mp hlt
      have hAqpos : 0 < A (q : ℝ≥0) ω := by
        have hpos : 0 < ENNReal.ofReal (A (q : ℝ≥0) ω) :=
          lt_trans (ENNReal.ofReal_pos.mpr hr) hq
        exact ENNReal.ofReal_pos.mp hpos
      have hrAq : r < A (q : ℝ≥0) ω := (ENNReal.ofReal_lt_ofReal_iff hAqpos).mp hq
      exact ⟨(hσ_fin_iff' ω).mpr ⟨(q : ℝ≥0), hrAq⟩, hfinω⟩
    · rintro ⟨hσfin, hfinω⟩
      obtain ⟨t, hrt⟩ := (hσ_fin_iff' ω).mp hσfin
      have hApos : 0 < A t ω := lt_trans hr hrt
      have h1 : ENNReal.ofReal r < ENNReal.ofReal (A t ω) :=
        (ENNReal.ofReal_lt_ofReal_iff hApos).mpr hrt
      have h2 : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
      have hof : ENNReal.ofReal r < terminalValue A ω := lt_of_lt_of_le h1 h2
      have hof' : ENNReal.ofReal r < ENNReal.ofReal (a ω) := by
        rwa [← ENNReal.ofReal_toReal hfinω] at hof
      have hapos : 0 < a ω := by
        have := lt_trans (ENNReal.ofReal_pos.mpr hr) hof'
        exact ENNReal.ofReal_pos.mp this
      exact (ENNReal.ofReal_lt_ofReal_iff hapos).mp hof'
  have hB_amb : MeasurableSet[hσ_stop'.ambientSpace] B := by
    rw [hB_eq]
    exact (node_measurableSet_ambientSpace_lt_top hσ_stop').inter
      (node_measurableSet_ambientSpace_of_filtration_zero hσ_stop' hGfin_meas0)
  have hB_inf : MeasurableSet[⨆ t : ℝ≥0, 𝓕 t] B := by
    rw [hB_eq]
    exact (node_measurableSet_iSup_lt_top hσ_stop').inter
      ((le_iSup (fun t : ℝ≥0 => 𝓕 t) 0) _ hGfin_meas0)
  obtain ⟨ξM, hξMint, hξMcond, hξMset⟩ :=
    node_condExp_stoppedValueWithTop (P := P) (𝓕 := 𝓕) h𝓕 hAinf_int hM
  obtain ⟨ξZ, hξZint, hξZcond, hξZset⟩ :=
    node_condExp_stoppedValueWithTop (P := P) (𝓕 := 𝓕) h𝓕 hζ hZ
  let Mσ : Ω → ℝ := stoppedValueWithTop M ξM σ
  let Zσ : Ω → ℝ := stoppedValueWithTop Z ξZ σ
  let Aσ : Ω → ℝ := stoppedValueWithTop A (fun _ => 0) σ
  have hMσ_int : Integrable Mσ P := by
    have h : Integrable (P[ξM | hσ_stop'.ambientSpace]) P := integrable_condExp
    exact h.congr (hξMcond hσ_stop').symm
  have hZσ_int : Integrable Zσ P := by
    have h : Integrable (P[ξZ | hσ_stop'.ambientSpace]) P := integrable_condExp
    exact h.congr (hξZcond hσ_stop').symm
  have hAσ_on_B : ∀ᵐ ω ∂P, ω ∈ B → 0 ≤ Aσ ω ∧ Aσ ω ≤ r ∧ Aσ ω ≤ a ω := by
    filter_upwards [hfin] with ω hfinω hωB
    have hωB' : ω ∈ {ω | σ ω < ⊤} ∩ Gfin := by rwa [← hB_eq]
    have hσfin : σ ω < ⊤ := hωB'.1
    cases hσval : σ ω with
    | top =>
      rw [hσval] at hσfin
      exact absurd hσfin (lt_irrefl _)
    | coe s =>
      have hAσeq : Aσ ω = A s ω := by simp only [Aσ, stoppedValueWithTop, hσval, WithTop.map_coe, WithTop.untopD_coe]
      have hσuntop : WithTop.untopD 0 (σ ω) = s := by simp only [hσval, WithTop.untopD_coe]
      have hAle : A s ω ≤ r := by
        have := hσ_val' ω hσfin
        rwa [hσuntop] at this
      have hA0 : 0 ≤ A s ω := by
        rw [← h0 ω]
        exact hmono ω zero_le
      have hAlea : A s ω ≤ a ω := by
        have hof : ENNReal.ofReal (A s ω) ≤ terminalValue A ω :=
          le_iSup (fun u : ℝ≥0 => ENNReal.ofReal (A u ω)) s
        have hof' : ENNReal.ofReal (A s ω) ≤ ENNReal.ofReal (a ω) := by
          rwa [← ENNReal.ofReal_toReal hfinω] at hof
        exact (ENNReal.ofReal_le_ofReal_iff (ha_nonneg ω)).mp hof'
      exact ⟨by rw [hAσeq]; exact hA0, by rw [hAσeq]; exact hAle, by rw [hAσeq]; exact hAlea⟩
  have hAσ_int_B : IntegrableOn Aσ B P := by
    refine IntegrableOn.of_bound (measure_lt_top P B) ?_ r ?_
    · have hsp : Measurable[𝓕.strictPast σ] Aσ :=
        measurable_strictPast_stoppedValueWithTop (𝓕 := 𝓕)
          (X := A) (hX := hpred.measurable) (τ := σ) (hτ := hσ_stop') (0 : ℝ)
      have hle_sp : 𝓕.strictPast σ ≤ hσ_stop'.ambientSpace :=
        (measurableSet_strictPast_inter_lt hσ_stop' hσ_stop').2
      have hle_amb : hσ_stop'.ambientSpace ≤ m := fun A hA => hA.1
      have hsp_amb : Measurable Aσ :=
        Measurable.mono hsp (le_trans hle_sp hle_amb) (le_refl _)
      exact hsp_amb.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem hBmeas, ae_restrict_of_ae hAσ_on_B] with ω hmem hbound
      have h := hbound hmem
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.1
  -- inequality for Mσ, Zσ
  have hineq_ae : ∀ᵐ ω ∂P, ω ∈ B → Mσ ω - Aσ ω ≤ Zσ ω := by
    filter_upwards [hle, hfin] with ω hωle hfinω hωB
    have hωB' : ω ∈ {ω | σ ω < ⊤} ∩ Gfin := by rwa [← hB_eq]
    have hσfin : σ ω < ⊤ := hωB'.1
    cases hσval : σ ω with
    | top =>
      rw [hσval] at hσfin
      exact absurd hσfin (lt_irrefl _)
    | coe s =>
      have hMs : Mσ ω = M s ω := by simp only [Mσ, stoppedValueWithTop, hσval, WithTop.map_coe, WithTop.untopD_coe]
      have hAs : Aσ ω = A s ω := by simp only [Aσ, stoppedValueWithTop, hσval, WithTop.map_coe, WithTop.untopD_coe]
      have hZs : Zσ ω = Z s ω := by simp only [Zσ, stoppedValueWithTop, hσval, WithTop.map_coe, WithTop.untopD_coe]
      rw [hMs, hAs, hZs]
      exact hωle s
  have hMZ_le : ∫ ω in B, (Mσ ω - Aσ ω) ∂P ≤ ∫ ω in B, Zσ ω ∂P :=
    setIntegral_mono_on_ae (hMσ_int.integrableOn.sub hAσ_int_B) hZσ_int.integrableOn hBmeas hineq_ae
  have hM_set : ∫ ω in B, Mσ ω ∂P = ∫ ω in B, a ω ∂P :=
    hξMset B hB_inf hσ_stop' hB_amb
  have hZ_set : ∫ ω in B, Zσ ω ∂P = ∫ ω in B, ζ ω ∂P :=
    hξZset B hB_inf hσ_stop' hB_amb
  have hMsA_sub : ∫ ω in B, (Mσ ω - Aσ ω) ∂P =
      ∫ ω in B, Mσ ω ∂P - ∫ ω in B, Aσ ω ∂P :=
    integral_sub hMσ_int.integrableOn hAσ_int_B
  have haA_sub : ∫ ω in B, (a ω - Aσ ω) ∂P =
      ∫ ω in B, a ω ∂P - ∫ ω in B, Aσ ω ∂P :=
    integral_sub hAinf_int.integrableOn hAσ_int_B
  have hInt_diff : ∫ ω in B, (a ω - r) ∂P ≤ ∫ ω in B, ζ ω ∂P := by
    have hstep1 : ∫ ω in B, (a ω - r) ∂P ≤ ∫ ω in B, (a ω - Aσ ω) ∂P := by
      refine setIntegral_mono_on_ae (hAinf_int.sub (integrable_const r)).integrableOn
        (hAinf_int.integrableOn.sub hAσ_int_B) hBmeas ?_
      filter_upwards [hAσ_on_B] with ω hω hωB
      have h := hω hωB
      linarith
    have hstep2 : ∫ ω in B, (a ω - Aσ ω) ∂P ≤ ∫ ω in B, ζ ω ∂P := by
      rw [haA_sub, ← hM_set, ← hMsA_sub, ← hZ_set]
      exact hMZ_le
    exact hstep1.trans hstep2
  -- convert to lintegrals
  let C : Set Ω := {ω | r ≤ a ω}
  have hCmeas : MeasurableSet C := ha_meas measurableSet_Ici
  have hofL : ENNReal.ofReal (∫ ω in B, (a ω - r) ∂P) =
      ∫⁻ ω in B, ENNReal.ofReal (a ω - r) ∂P := by
    have hInt : IntegrableOn (fun ω => a ω - r) B P :=
      (hAinf_int.sub (integrable_const r)).integrableOn
    have hnn : 0 ≤ᵐ[P.restrict B] fun ω => a ω - r := by
      change ∀ᵐ ω ∂P.restrict B, 0 ≤ a ω - r
      refine ae_restrict_of_forall_mem hBmeas ?_
      intro ω hω
      have h : r < a ω := hω
      linarith
    exact ofReal_integral_eq_lintegral_ofReal hInt hnn
  have hofR : ENNReal.ofReal (∫ ω in C, ζ ω ∂P) =
      ∫⁻ ω in C, ENNReal.ofReal (ζ ω) ∂P := by
    have hnn : 0 ≤ᵐ[P.restrict C] ζ := ae_restrict_of_ae hζ0
    exact ofReal_integral_eq_lintegral_ofReal hζ.integrableOn hnn
  have hζ_mono : ∫ ω in B, ζ ω ∂P ≤ ∫ ω in C, ζ ω ∂P := by
    refine setIntegral_mono_set hζ.integrableOn ?_ ?_
    · exact ae_restrict_of_ae hζ0
    · exact Filter.Eventually.of_forall fun ω hω => by
        have h : r < a ω := hω
        exact le_of_lt h
  have hInt_diff_C : ∫ ω in B, (a ω - r) ∂P ≤ ∫ ω in C, ζ ω ∂P :=
    hInt_diff.trans hζ_mono
  change ∫⁻ ω in B, ENNReal.ofReal (a ω - r) ∂P
      ≤ ∫⁻ ω in C, ENNReal.ofReal (ζ ω) ∂P
  rw [← hofL, ← hofR]
  exact ENNReal.ofReal_le_ofReal hInt_diff_C

private lemma node_isClosed_level_ge_of_rightContinuous {A : ℝ≥0 → ℝ} (hmono : Monotone A)
    (hrc : IsRightContinuous A) {r : ℝ} : IsClosed {t : ℝ≥0 | r ≤ A t} := by
  rw [isClosed_iff_clusterPt]
  intro x hx
  by_contra hnot
  have hxA : A x < r := lt_of_not_ge hnot
  have hS_gt : ∀ y ∈ {t : ℝ≥0 | r ≤ A t}, x < y := by
    intro y hy
    have hyr : r ≤ A y := hy
    by_contra hle
    have hyx : y ≤ x := le_of_not_gt hle
    exact not_lt_of_ge hyr (lt_of_le_of_lt (hmono hyx) hxA)
  have hex (n : ℕ) : ∃ y ∈ {t : ℝ≥0 | r ≤ A t}, dist y x < 1 / ((n : ℝ) + 1) := by
    have hball : Metric.ball x (1 / ((n : ℝ) + 1)) ∈ 𝓝 x :=
      Metric.ball_mem_nhds x (by positivity)
    have hmem : Metric.ball x (1 / ((n : ℝ) + 1)) ∩ {t : ℝ≥0 | r ≤ A t} ∈
        (𝓝 x ⊓ 𝓟 {t : ℝ≥0 | r ≤ A t}) := by
      rw [Filter.mem_inf_iff]
      exact ⟨_, hball, {t : ℝ≥0 | r ≤ A t}, Filter.mem_principal_self _, rfl⟩
    obtain ⟨y, hyball, hyS⟩ := hx.nonempty_of_mem hmem
    exact ⟨y, hyS, by simpa [Metric.mem_ball] using hyball⟩
  let y : ℕ → ℝ≥0 := fun n => Classical.choose (hex n)
  have hyS : ∀ n, r ≤ A (y n) := fun n => (Classical.choose_spec (hex n)).1
  have hydist : ∀ n, dist (y n) x < 1 / ((n : ℝ) + 1) := fun n =>
    (Classical.choose_spec (hex n)).2
  have hygt : ∀ n, x < y n := fun n => hS_gt (y n) (hyS n)
  have hlimdist : Tendsto (fun n : ℕ => dist (y n) x) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => (hydist n).le) ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hytend : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact hlimdist
  have hytend_gt : Tendsto y atTop (𝓝[>] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hytend, Filter.Eventually.of_forall hygt⟩
  have hAlim : Tendsto (fun n => A (y n)) atTop (𝓝 (A x)) :=
    (hrc x).tendsto.comp hytend_gt
  have hconst : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
  exact not_lt_of_ge (le_of_tendsto_of_tendsto hconst hAlim (Filter.Eventually.of_forall hyS)) hxA

private lemma node_debut_le_iff_of_rightContinuous {A : ℝ≥0 → Ω → ℝ} {r : ℝ} {ω : Ω}
    (hmono : Monotone fun t => A t ω) (hrc : IsRightContinuous fun t => A t ω) (t : ℝ≥0) :
    debut {p : ℝ≥0 × Ω | r ≤ A p.1 p.2} ω ≤ (t : WithTop ℝ≥0) ↔ r ≤ A t ω := by
  let S0 : Set ℝ≥0 := {s : ℝ≥0 | r ≤ A s ω}
  let S : Set (WithTop ℝ≥0) := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' S0
  have hσ : debut {p : ℝ≥0 × Ω | r ≤ A p.1 p.2} ω = sInf S := rfl
  rw [hσ]
  constructor
  · intro hle
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      rcases hx with ⟨s0, hs0, rfl⟩
      have hS0ne : S0.Nonempty := ⟨s0, hs0⟩
      have hcoe : sInf S = ((sInf S0 : ℝ≥0) : WithTop ℝ≥0) := by
        rw [WithTop.coe_sInf' hS0ne (OrderBot.bddBelow S0)]
      rw [hcoe] at hle
      have hsinf_le : sInf S0 ≤ t := WithTop.coe_le_coe.mp hle
      have hclosed : IsClosed S0 := node_isClosed_level_ge_of_rightContinuous hmono hrc
      have hmem : sInf S0 ∈ S0 := hclosed.csInf_mem hS0ne (OrderBot.bddBelow S0)
      exact le_trans hmem (hmono hsinf_le)
    · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty, sInf_empty] at hle
      exact False.elim (not_le_of_gt (WithTop.coe_lt_top t) hle)
  · intro hrt
    have hmem : (t : WithTop ℝ≥0) ∈ S := ⟨t, hrt, rfl⟩
    exact csInf_le (OrderBot.bddBelow S) hmem

private lemma node_measurableSet_ambientSpace_inter_lt {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    MeasurableSet[hτ.ambientSpace] (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) := by
  refine ⟨?_, fun t => ?_⟩
  · have hτm : MeasurableSet[m] {ω | (s : WithTop ℝ≥0) < τ ω} := by
      have hle : MeasurableSet[m] {ω | τ ω ≤ (s : WithTop ℝ≥0)} := 𝓕.le s _ (hτ s)
      have hEq : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [hEq]
      exact hle.compl
    exact (𝓕.le s A hA).inter hτm
  · by_cases hst : s ≤ t
    · have hAt : MeasurableSet[𝓕 t] A := 𝓕.mono hst A hA
      have hst_τ : MeasurableSet[𝓕 t] {ω | τ ω ≤ (s : WithTop ℝ≥0)} :=
        𝓕.mono hst _ (hτ s)
      have ht_τ : MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := hτ t
      have hset : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
          A ∩ ({ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        tauto
      rw [hset]
      exact hAt.inter (hst_τ.compl.inter ht_τ)
    · have hempty : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hlt⟩, hle⟩
        exact hst (WithTop.coe_le_coe.mp (hlt.le.trans hle))
      rw [hempty]
      exact @MeasurableSet.empty Ω (𝓕 t)

private lemma node_measurableSet_ambientSpace_le_time {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (m : ℝ≥0) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0)} := by
  refine ⟨𝓕.le m _ (hτ m), fun t => ?_⟩
  have hset : {ω | τ ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0)} ∩
      {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      {ω | τ ω ≤ ((min m t : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [WithTop.coe_min]
    constructor
    · rintro ⟨h1, h2⟩; exact le_min h1 h2
    · intro h; exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  rw [hset]
  exact 𝓕.mono (min_le_right _ _) _ (hτ (min m t))

private lemma node_measurableSet_iSup_of_ambientSpace_subset_lt_top {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {B : Set Ω} (hB : MeasurableSet[hτ.ambientSpace] B)
    (hsub : B ⊆ {ω | τ ω < ⊤}) :
    MeasurableSet[⨆ t : ℝ≥0, 𝓕 t] B := by
  have hEq : B = ⋃ n : ℕ, (B ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      have hfin : τ ω < ⊤ := hsub hω
      cases hval : τ ω with
      | top => simp [hval] at hfin
      | coe a => exact ⟨⌈a⌉₊, hω, WithTop.coe_le_coe.mpr (Nat.le_ceil a)⟩
    · rintro ⟨n, hω, _⟩; exact hω
  rw [hEq]
  refine MeasurableSet.iUnion fun n => ?_
  exact (le_iSup (fun t : ℝ≥0 => 𝓕 t) (n : ℝ≥0)) _ (hB.2 (n : ℝ≥0))

omit [IsProbabilityMeasure P] in
private lemma node_setIntegral_eq_of_ae_set {f : Ω → ℝ} {s t : Set Ω}
    (hst : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) :
    ∫ ω in s, f ω ∂P = ∫ ω in t, f ω ∂P := by
  have hbad : P {ω | ¬ (ω ∈ s ↔ ω ∈ t)} = 0 := ae_iff.mp hst
  have h : s =ᵐ[P] t := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hbad
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff] at hω ⊢
      exact fun hiff => hω.2 (hiff.mp hω.1)
    · refine measure_mono_null ?_ hbad
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff] at hω ⊢
      exact fun hiff => hω.2 (hiff.mpr hω.1)
  change ∫ ω, f ω ∂(P.restrict s) = ∫ ω, f ω ∂(P.restrict t)
  rw [Measure.restrict_congr_set h]

private lemma node_tail_ineq_right_of_regular
    [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (h0 : ∀ ω, A 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω)
    (hint : HasIntegrableLimit P A)
    {ζ : Ω → ℝ} (hζ : Integrable ζ P) (hζ0 : ∀ᵐ ω ∂P, 0 ≤ ζ ω)
    {M Z : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M)
    (hZ : IsRightContinuousCondExpProcess 𝓕 P ζ Z)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω in {ω | r < (terminalValue A ω).toReal},
        ENNReal.ofReal ((terminalValue A ω).toReal - r) ∂P
      ≤ ∫⁻ ω in {ω | r ≤ (terminalValue A ω).toReal}, ENNReal.ofReal (ζ ω) ∂P := by
  classical
  have hAd : Adapted 𝓕 A := hpred.stronglyAdapted.adapted
  have hTV_meas : Measurable (terminalValue A) := node_measurable_terminalValue hAd hmono
  let a : Ω → ℝ := fun ω => (terminalValue A ω).toReal
  have ha_meas : Measurable a := hTV_meas.ennreal_toReal
  have ha_nonneg : ∀ ω, 0 ≤ a ω := fun _ => ENNReal.toReal_nonneg
  have hfin : ∀ᵐ ω ∂P, terminalValue A ω ≠ ∞ :=
    (ae_lt_top hTV_meas (ne_of_lt hint)).mono fun ω hω => ne_of_lt hω
  have hAinf_int : Integrable a P := node_integrable_toReal_terminalValue hAd hmono hint
  let τ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | r ≤ A p.1 p.2}
  have hτ_le_iff : ∀ (ω : Ω) (t : ℝ≥0), τ ω ≤ (t : WithTop ℝ≥0) ↔ r ≤ A t ω :=
    fun ω t => node_debut_le_iff_of_rightContinuous (A := A) (r := r) (ω := ω) (hmono ω) (hrc ω) t
  have hτ_stop : IsStoppingTime 𝓕 τ := by
    intro t
    have hset : {ω | τ ω ≤ (t : WithTop ℝ≥0)} = {ω | r ≤ A t ω} := by
      ext ω; exact hτ_le_iff ω t
    rw [hset]
    exact hAd t (measurableSet_Ici (a := r))
  have hτ_pos : ∀ ω, 0 < τ ω := by
    intro ω
    have hnot : ¬ τ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [hτ_le_iff ω 0, h0 ω]
      exact not_le_of_gt hr
    exact lt_of_not_ge hnot
  have htime_pred : IsStronglyPredictable 𝓕 (timeProcess τ) := by
    have htime_eq : timeProcess τ = fun t ω => if r ≤ A t ω then (1 : ℝ) else 0 := by
      funext t ω
      simp only [timeProcess, Set.indicator, Set.mem_ofPred_eq]
      by_cases h : r ≤ A t ω
      · have h' : τ ω ≤ (t : WithTop ℝ≥0) := (hτ_le_iff ω t).mpr h
        rw [ite_eq_left h', ite_eq_left h]
      · have h' : ¬ τ ω ≤ (t : WithTop ℝ≥0) := fun hlt => h ((hτ_le_iff ω t).mp hlt)
        rw [ite_eq_right h', ite_eq_right h]
    rw [htime_eq]
    have hset_pred : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | r ≤ Function.uncurry A p} :=
      hpred.measurable measurableSet_Ici
    have hSm : StronglyMeasurable[𝓕.predictable]
        (fun p : ℝ≥0 × Ω => if r ≤ Function.uncurry A p then (1 : ℝ) else 0) :=
      StronglyMeasurable.ite hset_pred stronglyMeasurable_const stronglyMeasurable_const
    change StronglyMeasurable[𝓕.predictable]
      (Function.uncurry fun t ω => if r ≤ A t ω then (1 : ℝ) else 0)
    exact hSm
  have hτ_pred : IsPredictableTime 𝓕 P τ :=
    ((h1014 τ hτ_stop).out 2 1).mp htime_pred
  obtain ⟨σ, hσ⟩ := hτ_pred
  have hσ_stop : ∀ n, IsStoppingTime 𝓕 (σ n) := hσ.isStoppingTime
  have hGσ : ∀ᵐ ω ∂P, ∀ n, σ n ω < τ ω := by
    filter_upwards [hσ.lt] with ω hω n
    exact hω (hτ_pos ω) n
  let good : Ω → Prop := fun ω =>
    terminalValue A ω ≠ ∞ ∧ (∀ t, M t ω - A t ω ≤ Z t ω) ∧
      Monotone (fun n => σ n ω) ∧ Tendsto (fun n => σ n ω) atTop (𝓝 (τ ω)) ∧
      ∀ n, σ n ω < τ ω
  have hgood_ae : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hfin, hle, hσ.mono, hσ.tendsto, hGσ] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  let G : Set Ω := {ω | good ω}
  have hG0 : P Gᶜ = 0 := by
    have h : P {ω | ¬ good ω} = 0 := ae_iff.mp hgood_ae
    have hEq : Gᶜ = {ω | ¬ good ω} := by ext ω; simp [G]
    rw [hEq]; exact h
  have hGmeas0 : MeasurableSet[𝓕 0] G := by
    have hc : MeasurableSet[𝓕 0] Gᶜ := h𝓕.measurableSet_of_null 0 _ hG0
    simpa using hc.compl
  have hGmeas : MeasurableSet G := 𝓕.le 0 G hGmeas0
  have hgood_of_mem : ∀ {ω : Ω}, ω ∈ G → good ω := by
    intro ω h; simpa [G] using h
  have hAnonneg : ∀ t ω, 0 ≤ A t ω := fun t ω => by
    rw [← h0 ω]; exact hmono ω zero_le
  obtain ⟨ξM, hξMint, hξMcond, hξMset⟩ :=
    node_condExp_stoppedValueWithTop (P := P) (𝓕 := 𝓕) h𝓕 hAinf_int hM
  obtain ⟨ξZ, hξZint, hξZcond, hξZset⟩ :=
    node_condExp_stoppedValueWithTop (P := P) (𝓕 := 𝓕) h𝓕 hζ hZ
  let Aσ : ℕ → Ω → ℝ := fun n => stoppedValueWithTop A (fun _ => 0) (σ n)
  let Mσ : ℕ → Ω → ℝ := fun n => stoppedValueWithTop M ξM (σ n)
  let Zσ : ℕ → Ω → ℝ := fun n => stoppedValueWithTop Z ξZ (σ n)
  have hAσ_meas (n : ℕ) : Measurable (Aσ n) := by
    have hsp : Measurable[𝓕.strictPast (σ n)] (Aσ n) :=
      measurable_strictPast_stoppedValueWithTop (𝓕 := 𝓕) (X := A) (hX := hpred.measurable)
        (τ := σ n) (hτ := hσ_stop n) (0 : ℝ)
    have hle_sp : 𝓕.strictPast (σ n) ≤ (hσ_stop n).ambientSpace :=
      (measurableSet_strictPast_inter_lt (hσ_stop n) (hσ_stop n)).2
    exact Measurable.mono hsp (le_trans hle_sp (fun A hA => hA.1)) (le_refl _)
  have hAσ_nonneg (n : ℕ) (ω : Ω) : 0 ≤ Aσ n ω := by
    cases hval : σ n ω with
    | top => simp [Aσ, stoppedValueWithTop, hval]
    | coe t =>
      simp only [Aσ, stoppedValueWithTop, hval, WithTop.map_coe, WithTop.untopD_coe]
      exact hAnonneg t ω
  have hAσ_le_a_G : ∀ ω, ω ∈ G → ∀ n, Aσ n ω ≤ a ω := by
    intro ω hωG n
    have hωgood : good ω := hgood_of_mem hωG
    have hσfin : σ n ω < ⊤ := lt_of_lt_of_le (hωgood.2.2.2.2 n) le_top
    cases hval : σ n ω with
    | top => exact absurd hval (ne_of_lt hσfin)
    | coe t =>
      have hAeq : Aσ n ω = A t ω := by
        simp only [Aσ, stoppedValueWithTop, hval, WithTop.map_coe, WithTop.untopD_coe]
      rw [hAeq]
      have hfinω := hωgood.1
      have hof : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
        le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
      have hof' : ENNReal.ofReal (A t ω) ≤ ENNReal.ofReal (a ω) := by
        calc ENNReal.ofReal (A t ω) ≤ terminalValue A ω := hof
          _ = ENNReal.ofReal (a ω) := (ENNReal.ofReal_toReal hfinω).symm
      exact (ENNReal.ofReal_le_ofReal_iff (ha_nonneg ω)).mp hof'
  have hAσ_int (n : ℕ) : Integrable (Aσ n) P := by
    refine Integrable.mono_nonneg (g := a) hAinf_int (hAσ_meas n).aestronglyMeasurable ?_ ?_
    · exact Filter.Eventually.of_forall fun ω => hAσ_nonneg n ω
    · filter_upwards [hgood_ae] with ω hωG
      exact hAσ_le_a_G ω hωG n
  have hMσ_int (n : ℕ) : Integrable (Mσ n) P := by
    have h : Integrable (P[ξM | (hσ_stop n).ambientSpace]) P := integrable_condExp
    exact h.congr (hξMcond (hσ_stop n)).symm
  have hZσ_int (n : ℕ) : Integrable (Zσ n) P := by
    have h : Integrable (P[ξZ | (hσ_stop n).ambientSpace]) P := integrable_condExp
    exact h.congr (hξZcond (hσ_stop n)).symm
  -- basic inequality at each stopping time σ n
  have hbasic (n : ℕ) :
      ∀ B : Set Ω, MeasurableSet[(hσ_stop n).ambientSpace] B →
        ∫ ω in B, (a ω - Aσ n ω) ∂P ≤ ∫ ω in B, ζ ω ∂P := by
    intro B hB
    let B' : Set Ω := B ∩ G
    have hB'_amb : MeasurableSet[(hσ_stop n).ambientSpace] B' :=
      hB.inter (node_measurableSet_ambientSpace_of_filtration_zero (hσ_stop n) hGmeas0)
    have hB'_sub : B' ⊆ {ω | σ n ω < ⊤} := by
      intro ω hω
      exact lt_of_lt_of_le (hω.2.2.2.2.2 n) le_top
    have hB'_inf : MeasurableSet[⨆ t : ℝ≥0, 𝓕 t] B' :=
      node_measurableSet_iSup_of_ambientSpace_subset_lt_top (hσ_stop n) hB'_amb hB'_sub
    have hAB : ∀ᵐ ω ∂P, ω ∈ B ↔ ω ∈ B' := by
      filter_upwards [hgood_ae] with ω hωgood
      have hωG : ω ∈ G := hωgood
      simp only [B', Set.mem_inter_iff, hωG, and_true]
    have hrestL : ∫ ω in B, (a ω - Aσ n ω) ∂P = ∫ ω in B', (a ω - Aσ n ω) ∂P :=
      node_setIntegral_eq_of_ae_set hAB
    have hrestR : ∫ ω in B, ζ ω ∂P = ∫ ω in B', ζ ω ∂P :=
      node_setIntegral_eq_of_ae_set hAB
    rw [hrestL, hrestR]
    have hineq_ae : ∀ᵐ ω ∂P, ω ∈ B' → Mσ n ω - Aσ n ω ≤ Zσ n ω := by
      filter_upwards [hgood_ae] with ω hωG hωB
      have hleω := hωG.2.1
      have hσfin : σ n ω < ⊤ := hB'_sub hωB
      cases hval : σ n ω with
      | top => exact absurd hval (ne_of_lt hσfin)
      | coe t =>
        have hMs : Mσ n ω = M t ω := by
          simp only [Mσ, stoppedValueWithTop, hval, WithTop.map_coe, WithTop.untopD_coe]
        have hAs : Aσ n ω = A t ω := by
          simp only [Aσ, stoppedValueWithTop, hval, WithTop.map_coe, WithTop.untopD_coe]
        have hZs : Zσ n ω = Z t ω := by
          simp only [Zσ, stoppedValueWithTop, hval, WithTop.map_coe, WithTop.untopD_coe]
        rw [hMs, hAs, hZs]
        exact hleω t
    have hM_set : ∫ ω in B', Mσ n ω ∂P = ∫ ω in B', a ω ∂P :=
      hξMset B' hB'_inf (hσ_stop n) hB'_amb
    have hZ_set : ∫ ω in B', Zσ n ω ∂P = ∫ ω in B', ζ ω ∂P :=
      hξZset B' hB'_inf (hσ_stop n) hB'_amb
    have hMZ_le : ∫ ω in B', (Mσ n ω - Aσ n ω) ∂P ≤ ∫ ω in B', Zσ n ω ∂P :=
      setIntegral_mono_on_ae ((hMσ_int n).integrableOn.sub (hAσ_int n).integrableOn)
        (hZσ_int n).integrableOn hB'_amb.1 hineq_ae
    have haA_sub : ∫ ω in B', (a ω - Aσ n ω) ∂P =
        ∫ ω in B', a ω ∂P - ∫ ω in B', Aσ n ω ∂P :=
      integral_sub hAinf_int.integrableOn (hAσ_int n).integrableOn
    have hMZ_sub : ∫ ω in B', (Mσ n ω - Aσ n ω) ∂P =
        ∫ ω in B', Mσ n ω ∂P - ∫ ω in B', Aσ n ω ∂P :=
      integral_sub (hMσ_int n).integrableOn (hAσ_int n).integrableOn
    calc
      ∫ ω in B', (a ω - Aσ n ω) ∂P
          = ∫ ω in B', a ω ∂P - ∫ ω in B', Aσ n ω ∂P := haA_sub
      _ = ∫ ω in B', Mσ n ω ∂P - ∫ ω in B', Aσ n ω ∂P := by rw [← hM_set]
      _ = ∫ ω in B', (Mσ n ω - Aσ n ω) ∂P := hMZ_sub.symm
      _ ≤ ∫ ω in B', Zσ n ω ∂P := hMZ_le
      _ = ∫ ω in B', ζ ω ∂P := hZ_set
  -- Apre as monotone supremum of Aσ
  let Apre : Ω → ℝ := fun ω => if ω ∈ G then ⨆ k : ℕ, Aσ k ω else 0
  have hApre_mono (ω : Ω) (hωG : ω ∈ G) : Monotone fun k => Aσ k ω := by
    intro k l hkl
    have hωgood : good ω := hgood_of_mem hωG
    have hσkl : σ k ω ≤ σ l ω := hωgood.2.2.1 hkl
    have hσkfin : σ k ω < ⊤ := lt_of_lt_of_le (hωgood.2.2.2.2 k) le_top
    have hσlfin : σ l ω < ⊤ := lt_of_lt_of_le (hωgood.2.2.2.2 l) le_top
    cases hk : σ k ω with
    | top => exact absurd hk (ne_of_lt hσkfin)
    | coe b =>
      cases hl : σ l ω with
      | top => exact absurd hl (ne_of_lt hσlfin)
      | coe c =>
        have hbc : b ≤ c := WithTop.coe_le_coe.mp (by simpa [hk, hl] using hσkl)
        simp only [Aσ, stoppedValueWithTop, hk, hl, WithTop.map_coe, WithTop.untopD_coe]
        exact hmono ω hbc
  have hApre_bdd (ω : Ω) (hωG : ω ∈ G) : BddAbove (Set.range fun k => Aσ k ω) := by
    refine ⟨a ω, ?_⟩
    rintro y ⟨k, rfl⟩
    exact hAσ_le_a_G ω hωG k
  have hAσ_tend (ω : Ω) (hωG : ω ∈ G) :
      Tendsto (fun k => Aσ k ω) atTop (𝓝 (Apre ω)) := by
    have hApre_eq : Apre ω = ⨆ k, Aσ k ω := by simp [Apre, hωG]
    rw [hApre_eq]
    exact tendsto_atTop_ciSup (hApre_mono ω hωG) (hApre_bdd ω hωG)
  have hApre_nonneg (ω : Ω) : 0 ≤ Apre ω := by
    by_cases hωG : ω ∈ G
    · have hApre_eq : Apre ω = ⨆ k, Aσ k ω := by simp [Apre, hωG]
      rw [hApre_eq]
      exact (hAσ_nonneg 0 ω).trans (le_ciSup (hApre_bdd ω hωG) 0)
    · simp [Apre, hωG]
  have hApre_le_a_G : ∀ ω, ω ∈ G → Apre ω ≤ a ω := by
    intro ω hωG
    have hApre_eq : Apre ω = ⨆ k, Aσ k ω := by simp [Apre, hωG]
    rw [hApre_eq]
    exact ciSup_le (f := fun k : ℕ => Aσ k ω) (fun k => hAσ_le_a_G ω hωG k)
  let E : ℕ → Set Ω := fun m => {ω | τ ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0)} ∩ G
  let D : ℕ → ℕ → Set Ω := fun m k => {ω | σ k ω ≤ ((m : ℝ≥0) : WithTop ℝ≥0)} ∩ G
  have hD_meas (m k : ℕ) : MeasurableSet[(hσ_stop k).ambientSpace] (D m k) :=
    (node_measurableSet_ambientSpace_le_time (hσ_stop k) (m : ℝ≥0)).inter
      (node_measurableSet_ambientSpace_of_filtration_zero (hσ_stop k) hGmeas0)
  have hD_anti (m : ℕ) : Antitone (D m) := by
    intro k l hkl ω hω
    rcases hω with ⟨hσm, hωG⟩
    have hωgood : good ω := hgood_of_mem hωG
    have hσkl : σ k ω ≤ σ l ω := hωgood.2.2.1 hkl
    exact ⟨hσkl.trans hσm, hωG⟩
  have hD_inter (m : ℕ) : ⋂ k, D m k = E m := by
    ext ω
    by_cases hωG : ω ∈ G
    · have hωgood : good ω := hgood_of_mem hωG
      simp only [Set.mem_iInter, D, E, Set.mem_inter_iff, hωG, and_true, Set.mem_ofPred_eq]
      constructor
      · intro hall
        exact le_of_tendsto' hωgood.2.2.2.1 hall
      · intro hτm k
        exact (hωgood.2.2.2.2 k).le.trans hτm
    · simp [D, E, hωG]
  have hE_mono : Monotone E := by
    intro m n hmn ω hω
    refine ⟨?_, hω.2⟩
    change τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
    exact hω.1.trans (WithTop.coe_le_coe.mpr (by exact_mod_cast hmn))
  have hE_union : ⋃ m : ℕ, E m = {ω | τ ω < ⊤} ∩ G := by
    ext ω
    simp only [Set.mem_iUnion, E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hτm, hωG⟩
      exact ⟨hτm.trans_lt (WithTop.coe_lt_top (m : ℝ≥0)), hωG⟩
    · rintro ⟨hτfin, hωG⟩
      cases hval : τ ω with
      | top => simp [hval] at hτfin
      | coe t => exact ⟨⌈t⌉₊, WithTop.coe_le_coe.mpr (Nat.le_ceil t), hωG⟩
  have hE_meas (m : ℕ) : MeasurableSet (E m) := by
    rw [← hD_inter m]
    exact MeasurableSet.iInter fun k => (hD_meas m k).1
  have hApre_meas : Measurable Apre := by
    have hsup : Measurable fun ω : Ω => ⨆ k : ℕ, Aσ k ω :=
      Measurable.iSup (fun k => hAσ_meas k)
    exact Measurable.ite hGmeas hsup measurable_const
  -- pass k -> infinity for fixed m
  have hE_ineq (m : ℕ) :
      ∫ ω in E m, (a ω - Apre ω) ∂P ≤ ∫ ω in E m, ζ ω ∂P := by
    let Fk : ℕ → Ω → ℝ := fun k => (D m k).indicator (fun ω => a ω - Aσ k ω)
    let Flim : Ω → ℝ := (E m).indicator (fun ω => a ω - Apre ω)
    have hDm_meas (k : ℕ) : MeasurableSet (D m k) := (hD_meas m k).1
    have hFk_meas (k : ℕ) : AEStronglyMeasurable (Fk k) P :=
      (ha_meas.sub (hAσ_meas k)).indicator (hDm_meas k) |>.aestronglyMeasurable
    have hFk_dom (k : ℕ) : ∀ᵐ ω ∂P, ‖Fk k ω‖ ≤ a ω := by
      filter_upwards [hgood_ae] with ω hωG
      by_cases hmem : ω ∈ D m k
      · simp only [Fk, Set.indicator_of_mem hmem, Real.norm_eq_abs]
        have h0' := hAσ_nonneg k ω
        have h1' := hAσ_le_a_G ω hωG k
        have h2' := ha_nonneg ω
        rw [abs_of_nonneg (by linarith : 0 ≤ a ω - Aσ k ω)]
        linarith
      · simp only [Fk, Set.indicator_of_notMem hmem, Real.norm_eq_abs, abs_zero]
        exact ha_nonneg ω
    have hFk_lim : ∀ᵐ ω ∂P, Tendsto (fun k => Fk k ω) atTop (𝓝 (Flim ω)) := by
      filter_upwards [hgood_ae] with ω hωG
      by_cases hEm : ω ∈ E m
      · have hDall : ∀ k, ω ∈ D m k := fun j =>
          ⟨(hωG.2.2.2.2 j).le.trans hEm.1, hωG⟩
        have hFk_eq : ∀ k, Fk k ω = a ω - Aσ k ω := fun k => by
          simp only [Fk, Set.indicator_of_mem (hDall k)]
        have hFlim_eq : Flim ω = a ω - Apre ω := by
          simp only [Flim, Set.indicator_of_mem hEm]
        rw [hFlim_eq]
        have hlim : Tendsto (fun k => a ω - Aσ k ω) atTop (𝓝 (a ω - Apre ω)) :=
          tendsto_const_nhds.sub (hAσ_tend ω hωG)
        simpa only [hFk_eq] using hlim
      · have hex : ∃ k0, ω ∉ D m k0 := by
          by_contra hall
          push Not at hall
          have hmem : ω ∈ ⋂ k, D m k := Set.mem_iInter.mpr hall
          rw [hD_inter m] at hmem
          exact hEm hmem
        obtain ⟨k0, hk0⟩ := hex
        have hFk_zero : ∀ᶠ k in atTop, Fk k ω = 0 := by
          filter_upwards [eventually_ge_atTop k0] with k hk
          have hnot : ω ∉ D m k := fun hmem => hk0 ((hD_anti m hk) hmem)
          simp only [Fk, Set.indicator_of_notMem hnot]
        have hFlim_zero : Flim ω = 0 := by
          simp only [Flim, Set.indicator_of_notMem hEm]
        rw [hFlim_zero]
        exact tendsto_const_nhds.congr' (hFk_zero.mono fun k hk => hk.symm)
    have hFlim_dom : ∀ᵐ ω ∂P, ‖Flim ω‖ ≤ a ω := by
      filter_upwards [hgood_ae] with ω hωG
      by_cases hEm : ω ∈ E m
      · simp only [Flim, Set.indicator_of_mem hEm, Real.norm_eq_abs]
        have h0' := hApre_nonneg ω
        have h1' := hApre_le_a_G ω hωG
        have h2' := ha_nonneg ω
        rw [abs_of_nonneg (by linarith : 0 ≤ a ω - Apre ω)]
        linarith
      · simp only [Flim, Set.indicator_of_notMem hEm, Real.norm_eq_abs, abs_zero]
        exact ha_nonneg ω
    have hFlim_meas : AEStronglyMeasurable Flim P :=
      ((ha_meas.sub hApre_meas).indicator (hE_meas m)).aestronglyMeasurable
    have hEm_meas : MeasurableSet (E m) := hE_meas m
    have hlim1 : Tendsto (fun k => ∫ ω in D m k, (a ω - Aσ k ω) ∂P) atTop
        (𝓝 (∫ ω in E m, (a ω - Apre ω) ∂P)) := by
      have h := tendsto_integral_of_dominated_convergence (μ := P) (F := Fk) (f := Flim) a
        hFk_meas hAinf_int hFk_dom hFk_lim
      have hEqL : ∀ k, ∫ ω, Fk k ω ∂P = ∫ ω in D m k, (a ω - Aσ k ω) ∂P := by
        intro k
        simp only [Fk]
        exact integral_indicator (hDm_meas k) (f := fun ω => a ω - Aσ k ω)
      have hEqR : ∫ ω, Flim ω ∂P = ∫ ω in E m, (a ω - Apre ω) ∂P := by
        simp only [Flim]
        exact integral_indicator hEm_meas (f := fun ω => a ω - Apre ω)
      simpa only [hEqL, hEqR] using h
    let Gk : ℕ → Ω → ℝ := fun k => (D m k).indicator ζ
    let Glim : Ω → ℝ := (E m).indicator ζ
    have hGk_meas (k : ℕ) : AEStronglyMeasurable (Gk k) P :=
      (hζ.aestronglyMeasurable.indicator (hDm_meas k))
    have hGk_dom (k : ℕ) : ∀ᵐ ω ∂P, ‖Gk k ω‖ ≤ |ζ ω| := by
      filter_upwards with ω
      by_cases hmem : ω ∈ D m k
      · simp only [Gk, Set.indicator_of_mem hmem, Real.norm_eq_abs]
        exact le_rfl
      · simp only [Gk, Set.indicator_of_notMem hmem, norm_zero]; exact abs_nonneg _
    have hGk_lim : ∀ᵐ ω ∂P, Tendsto (fun k => Gk k ω) atTop (𝓝 (Glim ω)) := by
      filter_upwards [hgood_ae] with ω hωG
      by_cases hEm : ω ∈ E m
      · have hDall : ∀ k, ω ∈ D m k := fun j =>
          ⟨(hωG.2.2.2.2 j).le.trans hEm.1, hωG⟩
        have hGlim_eq : Glim ω = ζ ω := by simp only [Glim, Set.indicator_of_mem hEm]
        rw [hGlim_eq]
        exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k => by
          simp only [Gk, Set.indicator_of_mem (hDall k)])
      · have hex : ∃ k0, ω ∉ D m k0 := by
          by_contra hall
          push Not at hall
          have hmem : ω ∈ ⋂ k, D m k := Set.mem_iInter.mpr hall
          rw [hD_inter m] at hmem
          exact hEm hmem
        obtain ⟨k0, hk0⟩ := hex
        have hGlim_zero : Glim ω = 0 := by simp only [Glim, Set.indicator_of_notMem hEm]
        rw [hGlim_zero]
        have hGk_zero : ∀ᶠ k in atTop, Gk k ω = 0 := by
          filter_upwards [eventually_ge_atTop k0] with k hk
          have hnot : ω ∉ D m k := fun hmem => hk0 ((hD_anti m hk) hmem)
          simp only [Gk, Set.indicator_of_notMem hnot]
        exact tendsto_const_nhds.congr' (hGk_zero.mono fun k hk => hk.symm)
    have hGlim_dom : ∀ᵐ ω ∂P, ‖Glim ω‖ ≤ |ζ ω| := by
      filter_upwards with ω
      by_cases hEm : ω ∈ E m
      · simp only [Glim, Set.indicator_of_mem hEm, Real.norm_eq_abs]
        exact le_rfl
      · simp only [Glim, Set.indicator_of_notMem hEm, norm_zero]; exact abs_nonneg _
    have hGlim_meas : AEStronglyMeasurable Glim P :=
      (hζ.aestronglyMeasurable.indicator hEm_meas)
    have hlim2 : Tendsto (fun k => ∫ ω in D m k, ζ ω ∂P) atTop
        (𝓝 (∫ ω in E m, ζ ω ∂P)) := by
      have h := tendsto_integral_of_dominated_convergence (μ := P) (F := Gk) (f := Glim) (fun ω => |ζ ω|)
        hGk_meas hζ.abs hGk_dom hGk_lim
      have hEqL : ∀ k, ∫ ω, Gk k ω ∂P = ∫ ω in D m k, ζ ω ∂P := by
        intro k; simp only [Gk]; exact integral_indicator (hDm_meas k) (f := ζ)
      have hEqR : ∫ ω, Glim ω ∂P = ∫ ω in E m, ζ ω ∂P := by
        simp only [Glim]; exact integral_indicator hEm_meas (f := ζ)
      simpa only [hEqL, hEqR] using h
    exact le_of_tendsto_of_tendsto hlim1 hlim2
      (Filter.Eventually.of_forall fun k => hbasic k (D m k) (hD_meas m k))
  -- pass m -> infinity
  let Bg : Set Ω := {ω | τ ω < ⊤} ∩ G
  have hBg_meas : MeasurableSet Bg := by
    change MeasurableSet ({ω : Ω | τ ω < ⊤} ∩ G)
    rw [← hE_union]
    exact MeasurableSet.iUnion hE_meas
  have hBg_ineq : ∫ ω in Bg, (a ω - Apre ω) ∂P ≤ ∫ ω in Bg, ζ ω ∂P := by
    let Hm : ℕ → Ω → ℝ := fun m => (E m).indicator (fun ω => a ω - Apre ω)
    let Hlim : Ω → ℝ := Bg.indicator (fun ω => a ω - Apre ω)
    have hHm_lim : ∀ᵐ ω ∂P, Tendsto (fun m => Hm m ω) atTop (𝓝 (Hlim ω)) := by
      filter_upwards [hgood_ae] with ω hωG
      by_cases hBg : ω ∈ Bg
      · have hmemU : ω ∈ ⋃ m : ℕ, E m := by
          rw [hE_union]; exact hBg
        obtain ⟨m0, hm0⟩ := Set.mem_iUnion.mp hmemU
        have hEall : ∀ᶠ m in atTop, ω ∈ E m :=
          (eventually_ge_atTop m0).mono fun m hm => hE_mono hm hm0
        have hHlim_eq : Hlim ω = a ω - Apre ω := by
          simp only [Hlim, Set.indicator_of_mem hBg]
        rw [hHlim_eq]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hEall] with m hm
        simp only [Hm, Set.indicator_of_mem hm]
      · have hEzero : ∀ m, ω ∉ E m := by
          intro m hm
          have hmem : ω ∈ ⋃ m : ℕ, E m := Set.mem_iUnion.mpr ⟨m, hm⟩
          rw [hE_union] at hmem
          exact hBg hmem
        have hHlim_zero : Hlim ω = 0 := by
          simp only [Hlim, Set.indicator_of_notMem hBg]
        rw [hHlim_zero]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m => ?_)
        simp only [Hm, Set.indicator_of_notMem (hEzero m)]
    have hHm_meas (m : ℕ) : AEStronglyMeasurable (Hm m) P :=
      ((ha_meas.sub hApre_meas).indicator (hE_meas m)).aestronglyMeasurable
    have hHm_dom (m : ℕ) : ∀ᵐ ω ∂P, ‖Hm m ω‖ ≤ a ω := by
      filter_upwards [hgood_ae] with ω hωG
      by_cases hmem : ω ∈ E m
      · simp only [Hm, Set.indicator_of_mem hmem, Real.norm_eq_abs]
        have h0' := hApre_nonneg ω
        have h1' := hApre_le_a_G ω hωG
        have h2' := ha_nonneg ω
        rw [abs_of_nonneg (by linarith : 0 ≤ a ω - Apre ω)]
        linarith
      · simp only [Hm, Set.indicator_of_notMem hmem, Real.norm_eq_abs, abs_zero]
        exact ha_nonneg ω
    have hlim1 : Tendsto (fun m => ∫ ω in E m, (a ω - Apre ω) ∂P) atTop
        (𝓝 (∫ ω in Bg, (a ω - Apre ω) ∂P)) := by
      have h := tendsto_integral_of_dominated_convergence (μ := P) (F := Hm) (f := Hlim) a
        hHm_meas hAinf_int hHm_dom hHm_lim
      have hEqL : ∀ m, ∫ ω, Hm m ω ∂P = ∫ ω in E m, (a ω - Apre ω) ∂P := by
        intro m; simp only [Hm]; exact integral_indicator (hE_meas m) (f := fun ω => a ω - Apre ω)
      have hEqR : ∫ ω, Hlim ω ∂P = ∫ ω in Bg, (a ω - Apre ω) ∂P := by
        simp only [Hlim]; exact integral_indicator hBg_meas (f := fun ω => a ω - Apre ω)
      simpa only [hEqL, hEqR] using h
    let Jm : ℕ → Ω → ℝ := fun m => (E m).indicator ζ
    let Jlim : Ω → ℝ := Bg.indicator ζ
    have hJm_lim : ∀ᵐ ω ∂P, Tendsto (fun m => Jm m ω) atTop (𝓝 (Jlim ω)) := by
      filter_upwards [hgood_ae] with ω hωG
      by_cases hBg : ω ∈ Bg
      · have hmemU : ω ∈ ⋃ m : ℕ, E m := by rw [hE_union]; exact hBg
        obtain ⟨m0, hm0⟩ := Set.mem_iUnion.mp hmemU
        have hEall : ∀ᶠ m in atTop, ω ∈ E m :=
          (eventually_ge_atTop m0).mono fun m hm => hE_mono hm hm0
        have hJlim_eq : Jlim ω = ζ ω := by simp only [Jlim, Set.indicator_of_mem hBg]
        rw [hJlim_eq]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hEall] with m hm
        simp only [Jm, Set.indicator_of_mem hm]
      · have hEzero : ∀ m, ω ∉ E m := by
          intro m hm
          have hmem : ω ∈ ⋃ m : ℕ, E m := Set.mem_iUnion.mpr ⟨m, hm⟩
          rw [hE_union] at hmem
          exact hBg hmem
        have hJlim_zero : Jlim ω = 0 := by
          simp only [Jlim, Set.indicator_of_notMem hBg]
        rw [hJlim_zero]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun m => ?_)
        simp only [Jm, Set.indicator_of_notMem (hEzero m)]
    have hJm_meas (m : ℕ) : AEStronglyMeasurable (Jm m) P :=
      hζ.aestronglyMeasurable.indicator (hE_meas m)
    have hJm_dom (m : ℕ) : ∀ᵐ ω ∂P, ‖Jm m ω‖ ≤ |ζ ω| := by
      filter_upwards with ω
      by_cases hmem : ω ∈ E m
      · simp only [Jm, Set.indicator_of_mem hmem, Real.norm_eq_abs]
        exact le_rfl
      · simp only [Jm, Set.indicator_of_notMem hmem, norm_zero]; exact abs_nonneg _
    have hlim2 : Tendsto (fun m => ∫ ω in E m, ζ ω ∂P) atTop
        (𝓝 (∫ ω in Bg, ζ ω ∂P)) := by
      have h := tendsto_integral_of_dominated_convergence (μ := P) (F := Jm) (f := Jlim)
        (fun ω => |ζ ω|) hJm_meas hζ.abs hJm_dom hJm_lim
      have hEqL : ∀ m, ∫ ω, Jm m ω ∂P = ∫ ω in E m, ζ ω ∂P := by
        intro m; simp only [Jm]; exact integral_indicator (hE_meas m) (f := ζ)
      have hEqR : ∫ ω, Jlim ω ∂P = ∫ ω in Bg, ζ ω ∂P := by
        simp only [Jlim]; exact integral_indicator hBg_meas (f := ζ)
      simpa only [hEqL, hEqR] using h
    exact le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall hE_ineq)
  have hApre_le_r_Bg : ∀ ω, ω ∈ Bg → Apre ω ≤ r := by
    intro ω hωB
    have hωG := hωB.2
    have hωgood : good ω := hgood_of_mem hωG
    have hpre_eq : Apre ω = ⨆ k, Aσ k ω := by simp [Apre, hωG]
    rw [hpre_eq]
    refine ciSup_le (f := fun k : ℕ => Aσ k ω) (fun k => ?_)
    have hσltτ : σ k ω < τ ω := hωgood.2.2.2.2 k
    have hσfin : σ k ω < ⊤ := lt_of_lt_of_le hσltτ le_top
    have hAle : Aσ k ω = A (WithTop.untopD 0 (σ k ω)) ω := by
      cases hval : σ k ω with
      | top => exact absurd hval (ne_of_lt hσfin)
      | coe t =>
        simp only [Aσ, stoppedValueWithTop, hval, WithTop.map_coe, WithTop.untopD_coe]
    rw [hAle]
    by_contra hnot
    have hlt : r < A (WithTop.untopD 0 (σ k ω)) ω := lt_of_not_ge hnot
    cases hval : σ k ω with
    | top => exact absurd hval (ne_of_lt hσfin)
    | coe t =>
      rw [hval] at hlt
      simp only [WithTop.untopD_coe] at hlt
      have hle : τ ω ≤ ((t : ℝ≥0) : WithTop ℝ≥0) := (hτ_le_iff ω t).mpr hlt.le
      rw [hval] at hσltτ
      exact not_lt_of_ge hle hσltτ
  -- final inequalities
  let C : Set Ω := {ω | r ≤ a ω}
  let Cg : Set Ω := {ω | r ≤ a ω} ∩ G
  have hCmeas : MeasurableSet C := ha_meas measurableSet_Ici
  have hCg_meas : MeasurableSet Cg := hCmeas.inter hGmeas
  have hC_eq_Cg : ∀ᵐ ω ∂P, ω ∈ C ↔ ω ∈ Cg := by
    filter_upwards [hgood_ae] with ω hωG
    have hωGm : ω ∈ G := hωG
    simp only [C, Cg, Set.mem_inter_iff, hωGm, and_true]
  have hCg_sub_B : Bg ⊆ Cg := by
    intro ω hωB
    have hωG : ω ∈ G := hωB.2
    have hωgood : good ω := hgood_of_mem hωG
    refine ⟨?_, hωG⟩
    change r ≤ a ω
    have hτfin : τ ω < ⊤ := hωB.1
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, τ ω = (t : WithTop ℝ≥0) := by
      cases hval : τ ω with
      | top => simp [hval] at hτfin
      | coe t => exact ⟨t, rfl⟩
    have hrA : r ≤ A t ω := (hτ_le_iff ω t).mp (by rw [ht])
    have hof : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    have hof' : ENNReal.ofReal (A t ω) ≤ ENNReal.ofReal (a ω) := by
      calc ENNReal.ofReal (A t ω) ≤ terminalValue A ω := hof
        _ = ENNReal.ofReal (a ω) := (ENNReal.ofReal_toReal hωgood.1).symm
    have hAlea : A t ω ≤ a ω := (ENNReal.ofReal_le_ofReal_iff (ha_nonneg ω)).mp hof'
    exact hrA.trans hAlea
  have hzero_diff : ∀ ω ∈ Cg \ Bg, a ω - r = 0 := by
    intro ω hω
    rcases hω with ⟨hωC, hωnotB⟩
    have hωG : ω ∈ G := hωC.2
    have hωgood : good ω := hgood_of_mem hωG
    have hnotfin : ¬ τ ω < ⊤ := fun hfin => hωnotB ⟨hfin, hωG⟩
    have hnotge : ∀ t : ℝ≥0, ¬ r ≤ A t ω := by
      intro t hrt
      have hle : τ ω ≤ (t : WithTop ℝ≥0) := (hτ_le_iff ω t).mpr hrt
      exact hnotfin (hle.trans_lt (WithTop.coe_lt_top t))
    have hTV_le : terminalValue A ω ≤ ENNReal.ofReal r := by
      rw [node_terminalValue_eq_iSup_rat (A := A) hmono]
      refine iSup_le fun q : ℚ≥0 => ?_
      exact ENNReal.ofReal_le_ofReal (lt_of_not_ge (hnotge (q : ℝ≥0))).le
    have hale : a ω ≤ r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTV_le
      simpa [a, ENNReal.toReal_ofReal hr.le] using h
    have hge : r ≤ a ω := hωC.1
    linarith
  have hApre_int : Integrable Apre P := by
    refine Integrable.mono_nonneg (g := a) hAinf_int hApre_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hApre_nonneg) ?_
    filter_upwards [hgood_ae] with ω hωG
    have hωGm : ω ∈ G := hωG
    exact hApre_le_a_G ω hωGm
  have hInt_C : ∫ ω in C, (a ω - r) ∂P = ∫ ω in Bg, (a ω - r) ∂P := by
    have hC_eq : ∫ ω in C, (a ω - r) ∂P = ∫ ω in Cg, (a ω - r) ∂P :=
      node_setIntegral_eq_of_ae_set hC_eq_Cg
    have hEq2 : ∫ ω in Cg, (a ω - r) ∂P = ∫ ω in Bg, (a ω - r) ∂P :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hCg_meas hCg_sub_B hzero_diff
    exact hC_eq.trans hEq2
  have hC_ineq : ∫ ω in C, (a ω - r) ∂P ≤ ∫ ω in C, ζ ω ∂P := by
    rw [hInt_C]
    have hstep1 : ∫ ω in Bg, (a ω - r) ∂P ≤ ∫ ω in Bg, (a ω - Apre ω) ∂P := by
      refine setIntegral_mono_on_ae (hAinf_int.sub (integrable_const r)).integrableOn
        (hAinf_int.integrableOn.sub hApre_int.integrableOn) hBg_meas ?_
      filter_upwards [hgood_ae] with ω hωG hωB
      have hpre_le := hApre_le_r_Bg ω hωB
      linarith
    have hmonoζ : ∫ ω in Bg, ζ ω ∂P ≤ ∫ ω in C, ζ ω ∂P := by
      have hsub : Bg ⊆ C := fun ω hω => (hCg_sub_B hω).1
      refine setIntegral_mono_set hζ.integrableOn ?_ ?_
      · exact ae_restrict_of_ae hζ0
      · exact Filter.Eventually.of_forall fun ω hω => hsub hω
    exact hstep1.trans (hBg_ineq.trans hmonoζ)
  -- convert to lintegrals
  let B : Set Ω := {ω | r < a ω}
  have hBmeas : MeasurableSet B := ha_meas measurableSet_Ioi
  have hL_eq_C : ∫⁻ ω in B, ENNReal.ofReal (a ω - r) ∂P =
      ∫⁻ ω in C, ENNReal.ofReal (a ω - r) ∂P := by
    rw [← lintegral_indicator hBmeas, ← lintegral_indicator hCmeas]
    apply lintegral_congr
    intro ω
    by_cases hlt : r < a ω
    · rw [Set.indicator_of_mem (show ω ∈ B from hlt),
        Set.indicator_of_mem (show ω ∈ C from hlt.le)]
    · rw [Set.indicator_of_notMem (by simpa [B] using hlt)]
      by_cases hle : r ≤ a ω
      · have heq : a ω = r := le_antisymm (le_of_not_gt hlt) hle
        rw [Set.indicator_of_mem (show ω ∈ C from hle), heq, sub_self, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem (by simpa [C] using hle)]
  have hofL : ENNReal.ofReal (∫ ω in C, (a ω - r) ∂P) =
      ∫⁻ ω in C, ENNReal.ofReal (a ω - r) ∂P := by
    have hInt : IntegrableOn (fun ω => a ω - r) C P :=
      (hAinf_int.sub (integrable_const r)).integrableOn
    have hnn : 0 ≤ᵐ[P.restrict C] fun ω => a ω - r := by
      change ∀ᵐ ω ∂P.restrict C, 0 ≤ a ω - r
      refine ae_restrict_of_forall_mem hCmeas ?_
      intro ω hω
      have h : r ≤ a ω := hω
      linarith
    exact ofReal_integral_eq_lintegral_ofReal hInt hnn
  have hofR : ENNReal.ofReal (∫ ω in C, ζ ω ∂P) =
      ∫⁻ ω in C, ENNReal.ofReal (ζ ω) ∂P := by
    have hnn : 0 ≤ᵐ[P.restrict C] ζ := ae_restrict_of_ae hζ0
    exact ofReal_integral_eq_lintegral_ofReal hζ.integrableOn hnn
  change ∫⁻ ω in B, ENNReal.ofReal (a ω - r) ∂P ≤
    ∫⁻ ω in C, ENNReal.ofReal (ζ ω) ∂P
  rw [hL_eq_C, ← hofL, ← hofR]
  exact ENNReal.ofReal_le_ofReal hC_ineq

private lemma node_measurableSet_predictable_univ_prod_of_zero {A : Set Ω}
    (hA : MeasurableSet[𝓕 0] A) :
    MeasurableSet[𝓕.predictable] (Set.univ ×ˢ A) := by
  have hbot : MeasurableSet[𝓕.predictable] (({⊥} : Set ℝ≥0) ×ˢ A) := by
    have hA' : MeasurableSet[𝓕 ⊥] A := by simpa using hA
    simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (s := A) hA'
  have hpos : MeasurableSet[𝓕.predictable] (Set.Ioi (⊥ : ℝ≥0) ×ˢ A) := by
    have hA' : MeasurableSet[𝓕 (⊥ : ℝ≥0)] A := by simpa using hA
    simpa using measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (s := A) hA'
  have hEq : Set.univ ×ˢ A = (({⊥} : Set ℝ≥0) ×ˢ A) ∪ (Set.Ioi (⊥ : ℝ≥0) ×ˢ A) := by
    ext p
    rcases p with ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_Ioi]
    constructor
    · intro h
      by_cases hs : s = ⊥
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨lt_of_le_of_ne bot_le (Ne.symm hs), h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  rw [hEq]
  exact hbot.union hpos

omit [IsProbabilityMeasure P] in
private lemma node_regularize_process (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (hmono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)
    (hreg : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) ∨
            ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ A t ω) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 B ∧
      (∀ᵐ ω ∂P, ∀ t, B t ω = A t ω) ∧
      (∀ ω, B 0 ω = 0 ∧ Monotone fun t ↦ B t ω) ∧
      ((∀ ω, IsRightContinuous fun t ↦ B t ω) ∨
        ∀ ω, IsLeftContinuous fun t ↦ B t ω) := by
  classical
  let Nm : Set Ω := {ω | ¬ (A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)}
  have hNm0 : P Nm = 0 := ae_iff.mp hmono
  rcases hreg with hrc | hlc
  · let Nr : Set Ω := {ω | ¬ IsRightContinuous fun t ↦ A t ω}
    have hNr0 : P Nr = 0 := ae_iff.mp hrc
    let N : Set Ω := Nm ∪ Nr
    have hN0 : P N = 0 := measure_union_null hNm0 hNr0
    have hNmeas0 : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN0
    let G : Set Ω := Nᶜ
    have hGmeas0 : MeasurableSet[𝓕 0] G := hNmeas0.compl
    let B : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ G then A t ω else 0
    have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
      have h : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by
        rw [ae_iff]; simpa [G] using hN0
      exact h
    refine ⟨B, ?_, ?_, ?_, Or.inl ?_⟩
    · have hset : MeasurableSet[𝓕.predictable] (Set.univ ×ˢ G) :=
        node_measurableSet_predictable_univ_prod_of_zero hGmeas0
      have hite : StronglyMeasurable[𝓕.predictable]
          (fun p : ℝ≥0 × Ω => if p ∈ Set.univ ×ˢ G then Function.uncurry A p else 0) :=
        StronglyMeasurable.ite hset hpred stronglyMeasurable_const
      have hfun : (fun p : ℝ≥0 × Ω => if p ∈ Set.univ ×ˢ G then Function.uncurry A p else 0) =
          Function.uncurry B := by
        funext p
        rcases p with ⟨t, ω⟩
        by_cases hω : ω ∈ G <;> simp [B, Function.uncurry, hω]
      rw [hfun] at hite
      exact hite
    · filter_upwards [hGae] with ω hω t
      simp [B, hω]
    · intro ω
      by_cases hω : ω ∈ G
      · have hnotN : ω ∉ N := by simpa [G] using hω
        have hnotNm : ω ∉ Nm := fun h => hnotN (Or.inl h)
        have hA := Classical.not_not.mp hnotNm
        exact ⟨by simp [B, hω, hA.1], fun s t hst => by simp [B, hω, hA.2 hst]⟩
      · constructor
        · simp [B, hω]
        · intro s t hst; simp [B, hω]
    · intro ω
      by_cases hω : ω ∈ G
      · have hnotN : ω ∉ N := Set.mem_compl hω
        have hnotNr : ω ∉ Nr := fun h => hnotN (Set.mem_union_right _ h)
        have hrcω : IsRightContinuous fun t ↦ A t ω := Classical.not_not.mp hnotNr
        have hBeq : (fun t ↦ B t ω) = fun t ↦ A t ω := by
          funext t; simp [B, hω]
        rw [hBeq]; exact hrcω
      · have hconst : (fun t ↦ B t ω) = fun _ => (0 : ℝ) := by
          funext t; simp [B, hω]
        rw [hconst]
        intro a
        exact continuousWithinAt_const
  · let Nr : Set Ω := {ω | ¬ IsLeftContinuous fun t ↦ A t ω}
    have hNr0 : P Nr = 0 := ae_iff.mp hlc
    let N : Set Ω := Nm ∪ Nr
    have hN0 : P N = 0 := measure_union_null hNm0 hNr0
    have hNmeas0 : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN0
    let G : Set Ω := Nᶜ
    have hGmeas0 : MeasurableSet[𝓕 0] G := hNmeas0.compl
    let B : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ G then A t ω else 0
    have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
      have h : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by
        rw [ae_iff]; simpa [G] using hN0
      exact h
    refine ⟨B, ?_, ?_, ?_, Or.inr ?_⟩
    · have hset : MeasurableSet[𝓕.predictable] (Set.univ ×ˢ G) :=
        node_measurableSet_predictable_univ_prod_of_zero hGmeas0
      have hite : StronglyMeasurable[𝓕.predictable]
          (fun p : ℝ≥0 × Ω => if p ∈ Set.univ ×ˢ G then Function.uncurry A p else 0) :=
        StronglyMeasurable.ite hset hpred stronglyMeasurable_const
      have hfun : (fun p : ℝ≥0 × Ω => if p ∈ Set.univ ×ˢ G then Function.uncurry A p else 0) =
          Function.uncurry B := by
        funext p
        rcases p with ⟨t, ω⟩
        by_cases hω : ω ∈ G <;> simp [B, Function.uncurry, hω]
      rw [hfun] at hite
      exact hite
    · filter_upwards [hGae] with ω hω t
      simp [B, hω]
    · intro ω
      by_cases hω : ω ∈ G
      · have hnotN : ω ∉ N := by simpa [G] using hω
        have hnotNm : ω ∉ Nm := fun h => hnotN (Or.inl h)
        have hA := Classical.not_not.mp hnotNm
        exact ⟨by simp [B, hω, hA.1], fun s t hst => by simp [B, hω, hA.2 hst]⟩
      · constructor
        · simp [B, hω]
        · intro s t hst; simp [B, hω]
    · intro ω
      by_cases hω : ω ∈ G
      · have hnotN : ω ∉ N := Set.mem_compl hω
        have hnotNr : ω ∉ Nr := fun h => hnotN (Set.mem_union_right _ h)
        have hlcω : IsLeftContinuous fun t ↦ A t ω := Classical.not_not.mp hnotNr
        have hBeq : (fun t ↦ B t ω) = fun t ↦ A t ω := by
          funext t; simp [B, hω]
        rw [hBeq]; exact hlcω
      · have hconst : (fun t ↦ B t ω) = fun _ => (0 : ℝ) := by
          funext t; simp [B, hω]
        rw [hconst]
        intro a
        exact continuousWithinAt_const

omit [IsProbabilityMeasure P] in
private lemma node_eLpNorm_ennreal_eq {f : Ω → ℝ≥0∞} (hf : Measurable f) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqt : q ≠ ∞) :
    eLpNorm f q P = (∫⁻ ω, f ω ^ q.toReal ∂P) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hf.aestronglyMeasurable]
  simp only [enorm_eq_self]

omit [IsProbabilityMeasure P] in
private lemma node_eLpNorm_real_eq_of_nonneg {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[P] f)
    (hfm : Measurable f) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ∞) :
    eLpNorm f q P = (∫⁻ ω, ENNReal.ofReal (f ω ^ q.toReal) ∂P) ^ (1 / q.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hfm.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hf0] with ω hω
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hω,
    ENNReal.ofReal_rpow_of_nonneg hω ENNReal.toReal_nonneg]

omit [IsProbabilityMeasure P] in
private lemma node_eLpNorm_one_eq_ofReal_integral_nonneg {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[P] f)
    (hfm : AEStronglyMeasurable f P) (hfi : Integrable f P) :
    eLpNorm f 1 P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
  rw [eLpNorm_one_eq_lintegral_enorm hfm]
  rw [ofReal_integral_eq_lintegral_ofReal hfi hf0]
  apply lintegral_congr_ae
  filter_upwards [hf0] with ω hω
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]

omit [IsProbabilityMeasure P] in
private lemma node_tail_min {a : Ω → ℝ} {g : Ω → ℝ≥0∞}
    (ha_meas : Measurable a) {u : ℝ}
    (hkey : ∀ r : ℝ, 0 < r →
      ∫⁻ ω in {ω | r < a ω}, ENNReal.ofReal (a ω - r) ∂P
        ≤ ∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω in {ω | r < min (a ω) u}, ENNReal.ofReal (min (a ω) u - r) ∂P
      ≤ ∫⁻ ω in {ω | r ≤ min (a ω) u}, g ω ∂P := by
  by_cases hru : r < u
  · have hLset : {ω | r < min (a ω) u} = {ω | r < a ω} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lt_min_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hru⟩⟩
    have hRset : {ω | r ≤ min (a ω) u} = {ω | r ≤ a ω} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, le_min_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, hru.le⟩⟩
    rw [hLset, hRset]
    refine le_trans ?_ (hkey r hr)
    have hset_meas : MeasurableSet {ω : Ω | r < a ω} := ha_meas measurableSet_Ioi
    refine setLIntegral_mono' hset_meas ?_
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (min_le_left _ _) r)
  · have hLzero : ∫⁻ ω in {ω | r < min (a ω) u}, ENNReal.ofReal (min (a ω) u - r) ∂P = 0 := by
      refine setLIntegral_eq_zero (measurableSet_lt measurable_const (ha_meas.min measurable_const)) ?_
      intro ω hω
      exfalso
      exact hru (lt_of_lt_of_le hω (min_le_right _ _))
    rw [hLzero]
    exact bot_le

private lemma node_eLpNorm_terminalValue_le_of_regular
    [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (h0 : ∀ ω, A 0 ω = 0) (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hreg : (∀ ω, IsRightContinuous fun t ↦ A t ω) ∨
      ∀ ω, IsLeftContinuous fun t ↦ A t ω)
    (hint : HasIntegrableLimit P A)
    {ζ : Ω → ℝ} (hζ : Integrable ζ P) (hζ0 : ∀ᵐ ω ∂P, 0 ≤ ζ ω)
    {M Z : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M)
    (hZ : IsRightContinuousCondExpProcess 𝓕 P ζ Z)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm ζ p P := by
  classical
  have hPcomplete : P.IsComplete := h𝓕.isComplete
  have hAd : Adapted 𝓕 A := hpred.stronglyAdapted.adapted
  have hTV_meas : Measurable (terminalValue A) := node_measurable_terminalValue hAd hmono
  let a : Ω → ℝ := fun ω => (terminalValue A ω).toReal
  have ha_meas : Measurable a := hTV_meas.ennreal_toReal
  have ha_nonneg : ∀ ω, 0 ≤ a ω := fun _ => ENNReal.toReal_nonneg
  have hfin : ∀ᵐ ω ∂P, terminalValue A ω ≠ ∞ :=
    (ae_lt_top hTV_meas (ne_of_lt hint)).mono fun ω hω => ne_of_lt hω
  have hAinf_int : Integrable a P := node_integrable_toReal_terminalValue hAd hmono hint
  have hζ_meas : Measurable ζ :=
    (hζ.aestronglyMeasurable.aemeasurable.nullMeasurable).measurable_of_complete
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (ζ ω)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hζ_meas
  have hkey : ∀ r : ℝ, 0 < r →
      ∫⁻ ω in {ω | r < a ω}, ENNReal.ofReal (a ω - r) ∂P
        ≤ ∫⁻ ω in {ω | r ≤ a ω}, g ω ∂P := by
    intro r hr
    rcases hreg with hrc | hlc
    · exact node_tail_ineq_right_of_regular h𝓕 h1014 hpred h0 hmono hrc hint hζ hζ0 hM hZ hle hr
    · exact node_tail_ineq_left_of_regular h𝓕 hpred h0 hmono hlc hint hζ hζ0 hM hZ hle hr
  by_cases hp1 : p = 1
  · subst p
    have hle0 : M 0 ≤ᵐ[P] Z 0 := by
      filter_upwards [hle] with ω hω
      have h := hω 0
      rwa [h0 ω, sub_zero] at h
    have hM0_int : Integrable (M 0) P := by
      have h : Integrable (P[a | 𝓕 0]) P := integrable_condExp
      exact h.congr (hM.version 0).symm
    have hZ0_int : Integrable (Z 0) P := by
      have h : Integrable (P[ζ | 𝓕 0]) P := integrable_condExp
      exact h.congr (hZ.version 0).symm
    have hint_le : ∫ ω, M 0 ω ∂P ≤ ∫ ω, Z 0 ω ∂P :=
      integral_mono_ae hM0_int hZ0_int hle0
    have hM0_eq : ∫ ω, M 0 ω ∂P = ∫ ω, a ω ∂P := by
      calc ∫ ω, M 0 ω ∂P = ∫ ω, P[a | 𝓕 0] ω ∂P := integral_congr_ae (hM.version 0)
        _ = ∫ ω, a ω ∂P := integral_condExp (μ := P) (m := 𝓕 0) (m₀ := m) (f := a) (𝓕.le 0)
    have hZ0_eq : ∫ ω, Z 0 ω ∂P = ∫ ω, ζ ω ∂P := by
      calc ∫ ω, Z 0 ω ∂P = ∫ ω, P[ζ | 𝓕 0] ω ∂P := integral_congr_ae (hZ.version 0)
        _ = ∫ ω, ζ ω ∂P := integral_condExp (μ := P) (m := 𝓕 0) (m₀ := m) (f := ζ) (𝓕.le 0)
    have hintA_le : ∫ ω, a ω ∂P ≤ ∫ ω, ζ ω ∂P := by
      rw [← hM0_eq, ← hZ0_eq]
      exact hint_le
    have hL : eLpNorm (terminalValue A) 1 P = ENNReal.ofReal (∫ ω, a ω ∂P) := by
      rw [eLpNorm_one_eq_lintegral_enorm hTV_meas.aestronglyMeasurable]
      simp only [enorm_eq_self]
      have hTVeq : terminalValue A =ᵐ[P] fun ω => ENNReal.ofReal (a ω) := by
        filter_upwards [hfin] with ω hω
        simp [a, ENNReal.ofReal_toReal hω]
      rw [lintegral_congr_ae hTVeq]
      exact (ofReal_integral_eq_lintegral_ofReal hAinf_int
        (Filter.Eventually.of_forall ha_nonneg)).symm
    have hR : eLpNorm ζ 1 P = ENNReal.ofReal (∫ ω, ζ ω ∂P) :=
      node_eLpNorm_one_eq_ofReal_integral_nonneg hζ0 hζ.aestronglyMeasurable hζ
    rw [hL, hR, one_mul]
    exact ENNReal.ofReal_le_ofReal hintA_le
  by_cases hptop : p = ⊤
  · subst p
    by_cases hζzero : eLpNorm ζ ⊤ P = 0
    · have hζae : ζ =ᵐ[P] 0 :=
        (eLpNorm_eq_zero_iff (by simp : (⊤ : ℝ≥0∞) ≠ 0)).mp hζzero
      have hZ0_zero : Z 0 =ᵐ[P] 0 := by
        have hc : P[ζ | 𝓕 0] =ᵐ[P] 0 := by
          have h := condExp_congr_ae (μ := P) (m := 𝓕 0) hζae
          filter_upwards [h] with ω hω
          simpa using hω
        exact (hZ.version 0).trans hc
      have hle0 : M 0 ≤ᵐ[P] 0 := by
        filter_upwards [hle, hZ0_zero] with ω hω hz0
        have h := hω 0
        rw [h0 ω, sub_zero] at h
        linarith
      have hM0_int : Integrable (M 0) P := by
        have h : Integrable (P[a | 𝓕 0]) P := integrable_condExp
        exact h.congr (hM.version 0).symm
      have hM0_nonpos : ∫ ω, M 0 ω ∂P ≤ 0 := by
        have := integral_mono_ae hM0_int (integrable_zero Ω ℝ P) hle0
        simpa using this
      have hM0_eq : ∫ ω, M 0 ω ∂P = ∫ ω, a ω ∂P := by
        calc ∫ ω, M 0 ω ∂P = ∫ ω, P[a | 𝓕 0] ω ∂P := integral_congr_ae (hM.version 0)
          _ = ∫ ω, a ω ∂P := integral_condExp (μ := P) (m := 𝓕 0) (m₀ := m) (f := a) (𝓕.le 0)
      have ha_zero_int : ∫ ω, a ω ∂P = 0 := by
        have hle0' : ∫ ω, a ω ∂P ≤ 0 := by rwa [← hM0_eq]
        exact le_antisymm hle0' (integral_nonneg ha_nonneg)
      have ha_ae : a =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg ha_nonneg hAinf_int).mp ha_zero_int
      have hTVzero : terminalValue A =ᵐ[P] 0 := by
        filter_upwards [ha_ae, hfin] with ω haω hfinω
        have haω' : (terminalValue A ω).toReal = 0 := haω
        calc terminalValue A ω = ENNReal.ofReal ((terminalValue A ω).toReal) :=
              (ENNReal.ofReal_toReal hfinω).symm
          _ = ENNReal.ofReal 0 := by rw [haω']
          _ = 0 := by simp
      have hLzero : eLpNorm (terminalValue A) ⊤ P = 0 :=
        eLpNorm_eq_zero_of_ae_zero hTVzero
      rw [hLzero, hζzero, mul_zero]
    · have hmul : (⊤ : ℝ≥0∞) * eLpNorm ζ ⊤ P = ⊤ := ENNReal.top_mul hζzero
      rw [hmul]
      exact le_top
  · -- 1 < p < ∞
    let pr : ℝ := p.toReal
    have h1p : (1 : ℝ≥0∞) < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hpr1 : 1 < pr := by
      have h := (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞) hptop).mpr h1p
      simpa [pr] using h
    have hpr0 : 0 < pr := by linarith
    have hpsum : p = ENNReal.ofReal pr := (ENNReal.ofReal_toReal hptop).symm
    let au : ℕ → Ω → ℝ := fun n ω => min (a ω) (n : ℝ)
    have hau_meas (n : ℕ) : Measurable (au n) := ha_meas.min measurable_const
    have hau_nonneg (n : ℕ) (ω : Ω) : 0 ≤ au n ω :=
      le_min (ha_nonneg ω) (by positivity)
    have hau_bdd (n : ℕ) : ∃ C : ℝ, ∀ ω, au n ω ≤ C := ⟨n, fun ω => min_le_right _ _⟩
    have hkey_u (n : ℕ) : ∀ r : ℝ, 0 < r →
        ∫⁻ ω in {ω | r < au n ω}, ENNReal.ofReal (au n ω - r) ∂P
          ≤ ∫⁻ ω in {ω | r ≤ au n ω}, g ω ∂P := by
      intro r hr
      exact node_tail_min (a := a) (g := g) ha_meas hkey (u := (n : ℝ)) hr
    have hbound (n : ℕ) :
        (∫⁻ ω, ENNReal.ofReal (au n ω ^ pr) ∂P) ^ (1 / pr) ≤
          ENNReal.ofReal pr * (∫⁻ ω, g ω ^ pr ∂P) ^ (1 / pr) :=
      eLpNorm_integral_le_of_tail_real_bounded (hau_meas n) (hau_nonneg n) (hau_bdd n) hg_meas hpr1 (hkey_u n)
    let In : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, ENNReal.ofReal (au n ω ^ pr) ∂P
    have hIn_mono : Monotone fun n => fun ω => ENNReal.ofReal (au n ω ^ pr) := by
      intro n m hnm ω
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (hau_nonneg n ω)
      · exact min_le_min_left _ (by exact_mod_cast hnm)
      · exact hpr0.le
    have hIeq : (∫⁻ ω, ENNReal.ofReal (a ω ^ pr) ∂P) = ⨆ n : ℕ, In n := by
      have hsup : (∫⁻ ω, ENNReal.ofReal (a ω ^ pr) ∂P) =
          ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (au n ω ^ pr) ∂P := by
        apply lintegral_congr
        intro ω
        apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_ge (a ω)
          have hmin : au n ω = a ω := min_eq_left hn
          refine le_iSup_of_le (f := fun n : ℕ => ENNReal.ofReal (au n ω ^ pr)) n ?_
          rw [hmin]
        · refine iSup_le fun n => ?_
          apply ENNReal.ofReal_le_ofReal
          exact Real.rpow_le_rpow (hau_nonneg n ω) (min_le_left _ _) hpr0.le
      rw [hsup]
      exact lintegral_iSup (fun n => (ENNReal.measurable_ofReal.comp
        ((measurable_real_rpow_const pr).comp (hau_meas n)))) hIn_mono
    have hIpow : (∫⁻ ω, ENNReal.ofReal (a ω ^ pr) ∂P) ^ (1 / pr) =
        ⨆ n : ℕ, In n ^ (1 / pr) := by
      rw [hIeq]
      exact (ENNReal.orderIsoRpow (1 / pr) (by positivity)).map_iSup _
    have hmain : (∫⁻ ω, ENNReal.ofReal (a ω ^ pr) ∂P) ^ (1 / pr) ≤
        ENNReal.ofReal pr * (∫⁻ ω, g ω ^ pr ∂P) ^ (1 / pr) := by
      rw [hIpow]
      exact iSup_le hbound
    have hp0 : p ≠ 0 := by intro h; subst h; norm_num at hp
    have hL : eLpNorm (terminalValue A) p P =
        (∫⁻ ω, ENNReal.ofReal (a ω ^ pr) ∂P) ^ (1 / pr) := by
      rw [node_eLpNorm_ennreal_eq hTV_meas hp0 hptop]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [hfin] with ω hω
      rw [← ENNReal.ofReal_toReal hω]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hpr0.le]
    have hR : eLpNorm ζ p P = (∫⁻ ω, g ω ^ pr ∂P) ^ (1 / pr) := by
      rw [node_eLpNorm_real_eq_of_nonneg hζ0 hζ_meas hp0 hptop]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [hζ0] with ω hω
      dsimp [g, pr]
      rw [ENNReal.ofReal_rpow_of_nonneg hω ENNReal.toReal_nonneg]
    rw [hL, hR, hpsum]
    exact hmain

/-- [kallenberg2021], Proposition 10.20 (Garsia, Neveu), for integrable variables, assuming Theorem
10.14 as a hypothesis. -/
theorem eLpNorm_terminalValue_le_of_times [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (hmono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)
    (hreg : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) ∨ ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ A t ω)
    (hint : HasIntegrableLimit P A) {ζ : Ω → ℝ} (hζ : Integrable ζ P) (hζ0 : 0 ≤ᵐ[P] ζ) {M Z : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M) (hZ : IsRightContinuousCondExpProcess 𝓕 P ζ Z)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm ζ p P := by
  classical
  obtain ⟨B, hBpred, hBA, hB0mono, hBreg⟩ :=
    node_regularize_process (P := P) (𝓕 := 𝓕) h𝓕 hpred hmono hreg
  have hTV_eq : terminalValue B =ᵐ[P] terminalValue A := by
    filter_upwards [hBA] with ω hω
    simp [terminalValue, hω]
  have hB0 : ∀ ω, B 0 ω = 0 := fun ω => (hB0mono ω).1
  have hBmono : ∀ ω, Monotone fun t ↦ B t ω := fun ω => (hB0mono ω).2
  have hintB : HasIntegrableLimit P B := by
    unfold HasIntegrableLimit
    rw [lintegral_congr_ae hTV_eq]
    exact hint
  have hM_B : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue B ω).toReal) M := by
    refine ⟨fun t => ?_, hM.isRightContinuous⟩
    have hf_eq : (fun ω => (terminalValue B ω).toReal) =ᵐ[P]
        (fun ω => (terminalValue A ω).toReal) :=
      hTV_eq.mono fun ω hω => by simp [hω]
    exact (hM.version t).trans (condExp_congr_ae (μ := P) (m := 𝓕 t) hf_eq).symm
  have hle_B : ∀ᵐ ω ∂P, ∀ t, M t ω - B t ω ≤ Z t ω := by
    filter_upwards [hle, hBA] with ω h1 h2 t
    rw [h2 t]
    exact h1 t
  have hmain := node_eLpNorm_terminalValue_le_of_regular (P := P) (𝓕 := 𝓕) h𝓕 h1014
    hBpred hB0 hBmono hBreg hintB hζ hζ0 hM_B hZ hle_B hp
  have hL : eLpNorm (terminalValue A) p P = eLpNorm (terminalValue B) p P :=
    (eLpNorm_congr_ae hTV_eq).symm
  rw [hL]
  exact hmain

private lemma node_exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

private lemma node_exists_antitone_nnrat_gt (t : ℝ≥0) :
    ∃ u : ℕ → ℚ≥0, (∀ n, t < (u n : ℝ≥0)) ∧
      Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝 t) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) :=
    dense_of_exists_between fun a b hab ↦ by
      obtain ⟨q, h1, h2⟩ := node_exists_nnrat_between hab
      exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, -, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, fun n ↦ htu n, by simpa [Function.comp_def] using hut⟩

private lemma node_eq_of_isRightContinuous_eq_on_rationals {β : Type*} [TopologicalSpace β] [T2Space β]
    {f g : ℝ≥0 → β} (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : ∀ q : ℚ≥0, f (q : ℝ≥0) = g (q : ℝ≥0)) : f = g := by
  funext t
  obtain ⟨u, hgt, hlim⟩ := node_exists_antitone_nnrat_gt t
  have hu : Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hgt⟩
  have hf_t : Tendsto (fun n ↦ f (u n : ℝ≥0)) atTop (𝓝 (f t)) :=
    (show Tendsto f (𝓝[>] t) (𝓝 (f t)) from hf t).comp hu
  have hg_t : Tendsto (fun n ↦ g (u n : ℝ≥0)) atTop (𝓝 (g t)) :=
    (show Tendsto g (𝓝[>] t) (𝓝 (g t)) from hg t).comp hu
  have heq : (fun n ↦ f (u n : ℝ≥0)) = fun n ↦ g (u n : ℝ≥0) := by
    funext n
    exact h (u n)
  rw [heq] at hf_t
  exact tendsto_nhds_unique hf_t hg_t

private lemma node_nonneg_of_isRightContinuous_of_rationals {f : ℝ≥0 → ℝ}
    (hf : IsRightContinuous f) (hq : ∀ q : ℚ≥0, 0 ≤ f (q : ℝ≥0)) : ∀ t, 0 ≤ f t := by
  intro t
  by_contra hneg
  have hlt : f t < 0 := lt_of_not_ge hneg
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf t) (-f t) (by linarith)
  let δ' : ℝ≥0 := min (Real.toNNReal δ) 1
  have hδ'pos : 0 < δ' := lt_min (by positivity) (by norm_num)
  obtain ⟨q, htq, hqt⟩ := node_exists_nnrat_between (a := t) (b := t + δ') (lt_add_of_pos_right t hδ'pos)
  have hmem : (q : ℝ≥0) ∈ Set.Ioi t := htq
  have hdist : dist (q : ℝ≥0) t < δ := by
    rw [NNReal.dist_eq]
    have hq' : ((q : ℝ≥0) : ℝ) - (t : ℝ) < δ := by
      have hqcast : ((q : ℝ≥0) : ℝ) < (t : ℝ) + (δ' : ℝ) := by exact_mod_cast hqt
      have hδ'le : (δ' : ℝ) ≤ δ := by
        have h1 : (δ' : ℝ) ≤ (Real.toNNReal δ : ℝ) := by
          exact_mod_cast min_le_left (Real.toNNReal δ) (1 : ℝ≥0)
        have h2 : (Real.toNNReal δ : ℝ) = δ := Real.coe_toNNReal δ hδ.le
        linarith
      linarith
    have hnonneg : 0 ≤ ((q : ℝ≥0) : ℝ) - (t : ℝ) := by
      have : (t : ℝ) ≤ ((q : ℝ≥0) : ℝ) := by exact_mod_cast htq.le
      linarith
    rw [abs_of_nonneg hnonneg]
    exact hq'
  have hclose := hball hmem hdist
  rw [Real.dist_eq] at hclose
  have hlt0 : f (q : ℝ≥0) < 0 := by
    have := (abs_lt.mp hclose).2
    linarith
  exact not_lt_of_ge (hq q) hlt0

/-- [kallenberg2021], Proposition 10.20, with conditional expectations in `[0, ∞]`, assuming Theorem
10.14. -/
theorem eLpNorm_terminalValue_le_of_condLExp_of_times [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (hmono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)
    (hreg : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) ∨ ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ A t ω)
    {ζ : Ω → ℝ≥0∞} (hζ : Measurable ζ) {M Z : ℝ≥0 → Ω → ℝ≥0∞}
    (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t])
    (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hZ : ∀ t, Z t =ᵐ[P] P⁻[ζ | 𝓕 t])
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm ζ p P := by
  classical
  obtain ⟨B, hBpred, hBA, hB0mono, hBreg⟩ :=
    node_regularize_process (P := P) (𝓕 := 𝓕) h𝓕 hpred hmono hreg
  have hTV_eq : terminalValue B =ᵐ[P] terminalValue A := by
    filter_upwards [hBA] with ω hω
    simp [terminalValue, hω]
  have hB0 : ∀ ω, B 0 ω = 0 := fun ω => (hB0mono ω).1
  have hBmono : ∀ ω, Monotone fun t ↦ B t ω := fun ω => (hB0mono ω).2
  have hM_B : ∀ t, M t =ᵐ[P] P⁻[terminalValue B | 𝓕 t] := by
    intro t
    exact (hM t).trans (condLExp_congr_ae (P := P) (mΩ := 𝓕 t) hTV_eq).symm
  have hle_B : ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (B t ω) := by
    filter_upwards [hle, hBA] with ω h1 h2 t
    rw [h2 t]
    exact h1 t
  have hL : eLpNorm (terminalValue A) p P = eLpNorm (terminalValue B) p P :=
    (eLpNorm_congr_ae hTV_eq).symm
  by_cases hp_top : p = ⊤
  · subst p
    by_cases hζzero : eLpNorm ζ ⊤ P = 0
    · have hζae : ζ =ᵐ[P] 0 :=
        (eLpNorm_eq_zero_iff (by simp : (⊤ : ℝ≥0∞) ≠ 0)).mp hζzero
      have hZ0_zero : Z 0 =ᵐ[P] 0 := by
        have hc : P⁻[ζ | 𝓕 0] =ᵐ[P] 0 := by
          have h := condLExp_congr_ae (P := P) (mΩ := 𝓕 0) hζae
          filter_upwards [h] with ω hω
          simpa using hω
        exact (hZ 0).trans hc
      have hM0_zero : M 0 =ᵐ[P] 0 := by
        filter_upwards [hle_B, hZ0_zero] with ω hω hz0
        have h := hω 0
        rw [hB0 ω, ENNReal.ofReal_zero, add_zero] at h
        have hz0' : Z 0 ω = 0 := by simpa using hz0
        have hle0 : M 0 ω ≤ 0 := by simpa [hz0'] using h
        simpa using hle0
      have hcond_zero : P⁻[terminalValue B | 𝓕 0] =ᵐ[P] 0 :=
        (hM_B 0).symm.trans hM0_zero
      have hTV_int0 : ∫⁻ ω, terminalValue B ω ∂P = 0 := by
        calc ∫⁻ ω, terminalValue B ω ∂P = ∫⁻ ω, P⁻[terminalValue B | 𝓕 0] ω ∂P :=
              (lintegral_condLExp (𝓕.le 0) P (terminalValue B)).symm
          _ = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae hcond_zero
          _ = 0 := by simp
      have hTV_meas : Measurable (terminalValue B) :=
        node_measurable_terminalValue hBpred.stronglyAdapted.adapted hBmono
      have hTVzero : terminalValue B =ᵐ[P] 0 :=
        (lintegral_eq_zero_iff hTV_meas).mp hTV_int0
      have hL0 : eLpNorm (terminalValue B) ⊤ P = 0 :=
        eLpNorm_eq_zero_of_ae_zero hTVzero
      rw [hL, hL0, hζzero]
      simp
    · have hmul : (⊤ : ℝ≥0∞) * eLpNorm ζ ⊤ P = ⊤ := ENNReal.top_mul hζzero
      rw [hL]
      change eLpNorm (terminalValue B) ⊤ P ≤ (⊤ : ℝ≥0∞) * eLpNorm ζ ⊤ P
      rw [hmul]
      exact le_top
  · have hp0 : p ≠ 0 := by intro h; subst h; norm_num at hp
    by_cases hζtop : eLpNorm ζ p P = ⊤
    · rw [hL, hζtop]
      have hp0' : p ≠ 0 := hp0
      rw [ENNReal.mul_top hp0']
      exact le_top
    · have hζlt : eLpNorm ζ p P < ∞ := lt_top_iff_ne_top.mpr hζtop
      have hζLp : ∫⁻ ω, ζ ω ^ p.toReal ∂P < ∞ := by
        have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (μ := P) hp0 hp_top hζlt
        simpa only [enorm_eq_self] using h
      have hζ_le_add : ∀ ω, ζ ω ≤ 1 + ζ ω ^ p.toReal := by
        intro ω
        by_cases hx : ζ ω ≤ 1
        · exact hx.trans (le_add_of_nonneg_right zero_le)
        · have hx1 : 1 ≤ ζ ω := le_of_not_ge hx
          have hp1r : (1 : ℝ) ≤ p.toReal := by
            have := ENNReal.toReal_mono hp_top hp
            simpa using this
          exact (ENNReal.le_rpow_self_of_one_le hx1 hp1r).trans (le_add_of_nonneg_left zero_le)
      have hEζ : ∫⁻ ω, ζ ω ∂P < ∞ := by
        have hle1 : ∫⁻ ω, ζ ω ∂P ≤ 1 + ∫⁻ ω, ζ ω ^ p.toReal ∂P := by
          calc ∫⁻ ω, ζ ω ∂P ≤ ∫⁻ ω, (1 + ζ ω ^ p.toReal) ∂P := lintegral_mono hζ_le_add
            _ = ∫⁻ ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, ζ ω ^ p.toReal ∂P :=
                lintegral_add_left measurable_const _
            _ = 1 + ∫⁻ ω, ζ ω ^ p.toReal ∂P := by simp
        exact lt_of_le_of_lt hle1 (ENNReal.add_lt_top.mpr ⟨by simp, hζLp⟩)
      have hζfin_ae : ∀ᵐ ω ∂P, ζ ω ≠ ∞ :=
        (ae_lt_top hζ hEζ.ne).mono fun ω hω => ne_of_lt hω
      let ζr : Ω → ℝ := fun ω => (ζ ω).toReal
      have hζr_meas : Measurable ζr := hζ.ennreal_toReal
      have hζr_nonneg : ∀ ω, 0 ≤ ζr ω := fun _ => ENNReal.toReal_nonneg
      have hζr_int : Integrable ζr P := by
        refine ⟨hζr_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm]
        have hEq : ∀ᵐ ω ∂P, ‖ζr ω‖ₑ = ζ ω := by
          filter_upwards [hζfin_ae] with ω hω
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hζr_nonneg ω),
            ENNReal.ofReal_toReal hω]
        calc ∫⁻ ω, ‖ζr ω‖ₑ ∂P = ∫⁻ ω, ζ ω ∂P := lintegral_congr_ae hEq
          _ < ∞ := hEζ
      -- bound integral of terminalValue B via the inequality at 0
      have hM0_le_Z0 : M 0 ≤ᵐ[P] Z 0 := by
        filter_upwards [hle_B] with ω hω
        have h := hω 0
        rwa [hB0 ω, ENNReal.ofReal_zero, add_zero] at h
      have hM0_aem : AEMeasurable (M 0) P := by
        have h : AEMeasurable (P⁻[terminalValue B | 𝓕 0]) P :=
          ((measurable_condLExp (𝓕 0) P (terminalValue B)).mono (𝓕.le 0) (le_refl _)).aemeasurable
        have heq : M 0 =ᵐ[P] P⁻[terminalValue B | 𝓕 0] := hM_B 0
        exact h.congr heq.symm
      have hZ0_aem : AEMeasurable (Z 0) P := by
        have h : AEMeasurable (P⁻[ζ | 𝓕 0]) P :=
          ((measurable_condLExp (𝓕 0) P ζ).mono (𝓕.le 0) (le_refl _)).aemeasurable
        have heq : Z 0 =ᵐ[P] P⁻[ζ | 𝓕 0] := hZ 0
        exact h.congr heq.symm
      have hM0_le_int : ∫⁻ ω, M 0 ω ∂P ≤ ∫⁻ ω, Z 0 ω ∂P :=
        lintegral_mono_ae hM0_le_Z0
      have hintB : HasIntegrableLimit P B := by
        unfold HasIntegrableLimit
        have h1 : ∫⁻ ω, terminalValue B ω ∂P = ∫⁻ ω, P⁻[terminalValue B | 𝓕 0] ω ∂P :=
          (lintegral_condLExp (𝓕.le 0) P (terminalValue B)).symm
        have h2 : ∫⁻ ω, P⁻[terminalValue B | 𝓕 0] ω ∂P = ∫⁻ ω, M 0 ω ∂P :=
          lintegral_congr_ae (hM_B 0).symm
        have h3 : ∫⁻ ω, Z 0 ω ∂P = ∫⁻ ω, P⁻[ζ | 𝓕 0] ω ∂P :=
          lintegral_congr_ae (hZ 0)
        have h4 : ∫⁻ ω, P⁻[ζ | 𝓕 0] ω ∂P = ∫⁻ ω, ζ ω ∂P :=
          lintegral_condLExp (𝓕.le 0) P ζ
        calc ∫⁻ ω, terminalValue B ω ∂P
            = ∫⁻ ω, P⁻[terminalValue B | 𝓕 0] ω ∂P := h1
          _ = ∫⁻ ω, M 0 ω ∂P := h2
          _ ≤ ∫⁻ ω, Z 0 ω ∂P := hM0_le_int
          _ = ∫⁻ ω, P⁻[ζ | 𝓕 0] ω ∂P := h3
          _ = ∫⁻ ω, ζ ω ∂P := h4
          _ < ∞ := hEζ
      have hBAd : Adapted 𝓕 B := hBpred.stronglyAdapted.adapted
      have hTVB_meas : Measurable (terminalValue B) := node_measurable_terminalValue hBAd hBmono
      let a : Ω → ℝ := fun ω => (terminalValue B ω).toReal
      have ha_meas : Measurable a := hTVB_meas.ennreal_toReal
      have ha_nonneg : ∀ ω, 0 ≤ a ω := fun _ => ENNReal.toReal_nonneg
      have hfinB : ∀ᵐ ω ∂P, terminalValue B ω ≠ ∞ :=
        (ae_lt_top hTVB_meas (ne_of_lt hintB)).mono fun ω hω => ne_of_lt hω
      have hAint : Integrable a P := node_integrable_toReal_terminalValue hBAd hBmono hintB
      obtain ⟨Mr0, hMr0⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) h𝓕 hAint).1
      obtain ⟨Zr0, hZr0⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) h𝓕 hζr_int).1
      have hTV_ofReal : terminalValue B =ᵐ[P] fun ω => ENNReal.ofReal (a ω) := by
        filter_upwards [hfinB] with ω hω
        simp [a, ENNReal.ofReal_toReal hω]
      have hζ_ofReal : ζ =ᵐ[P] fun ω => ENNReal.ofReal (ζr ω) := by
        filter_upwards [hζfin_ae] with ω hω
        simp [ζr, ENNReal.ofReal_toReal hω]
      have hMq : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω = ENNReal.ofReal (Mr0 (q : ℝ≥0) ω) := by
        refine ae_all_iff.mpr fun q => ?_
        have h1 : M (q : ℝ≥0) =ᵐ[P] P⁻[fun ω => ENNReal.ofReal (a ω) | 𝓕 (q : ℝ≥0)] := by
          have hc := condLExp_congr_ae (P := P) (mΩ := 𝓕 (q : ℝ≥0)) hTV_ofReal
          exact (hM_B (q : ℝ≥0)).trans hc
        have h2 : P⁻[fun ω => ENNReal.ofReal (a ω) | 𝓕 (q : ℝ≥0)] =ᵐ[P]
            fun ω => ENNReal.ofReal (P[a | 𝓕 (q : ℝ≥0)] ω) :=
          condLExp_ofReal (𝓕 (q : ℝ≥0)) hAint (Filter.Eventually.of_forall ha_nonneg)
        have h3 : (fun ω => ENNReal.ofReal (P[a | 𝓕 (q : ℝ≥0)] ω)) =ᵐ[P]
            fun ω => ENNReal.ofReal (Mr0 (q : ℝ≥0) ω) :=
          (hMr0.version (q : ℝ≥0)).symm.fun_comp ENNReal.ofReal
        exact h1.trans (h2.trans h3)
      have hZq : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, Z (q : ℝ≥0) ω = ENNReal.ofReal (Zr0 (q : ℝ≥0) ω) := by
        refine ae_all_iff.mpr fun q => ?_
        have h1 : Z (q : ℝ≥0) =ᵐ[P] P⁻[fun ω => ENNReal.ofReal (ζr ω) | 𝓕 (q : ℝ≥0)] := by
          have hc := condLExp_congr_ae (P := P) (mΩ := 𝓕 (q : ℝ≥0)) hζ_ofReal
          exact (hZ (q : ℝ≥0)).trans hc
        have h2 : P⁻[fun ω => ENNReal.ofReal (ζr ω) | 𝓕 (q : ℝ≥0)] =ᵐ[P]
            fun ω => ENNReal.ofReal (P[ζr | 𝓕 (q : ℝ≥0)] ω) :=
          condLExp_ofReal (𝓕 (q : ℝ≥0)) hζr_int (Filter.Eventually.of_forall hζr_nonneg)
        have h3 : (fun ω => ENNReal.ofReal (P[ζr | 𝓕 (q : ℝ≥0)] ω)) =ᵐ[P]
            fun ω => ENNReal.ofReal (Zr0 (q : ℝ≥0) ω) :=
          (hZr0.version (q : ℝ≥0)).symm.fun_comp ENNReal.ofReal
        exact h1.trans (h2.trans h3)
      have hM_all : ∀ᵐ ω ∂P, ∀ t, M t ω = ENNReal.ofReal (Mr0 t ω) := by
        have hrc_ofReal : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 =>
            ENNReal.ofReal (Mr0 t ω) :=
          hMr0.isRightContinuous.mono fun ω hω =>
            hω.continuous_comp ENNReal.continuous_ofReal
        filter_upwards [hMrc, hrc_ofReal, hMq] with ω hrc1 hrc2 hq
        have hfun := node_eq_of_isRightContinuous_eq_on_rationals (β := ℝ≥0∞)
          (f := fun t => M t ω) (g := fun t => ENNReal.ofReal (Mr0 t ω)) hrc1 hrc2 (fun q => hq q)
        intro t
        exact congrFun hfun t
      have hZ_all : ∀ᵐ ω ∂P, ∀ t, Z t ω = ENNReal.ofReal (Zr0 t ω) := by
        have hrc_ofReal : ∀ᵐ ω ∂P, IsRightContinuous fun t : ℝ≥0 =>
            ENNReal.ofReal (Zr0 t ω) :=
          hZr0.isRightContinuous.mono fun ω hω =>
            hω.continuous_comp ENNReal.continuous_ofReal
        filter_upwards [hZrc, hrc_ofReal, hZq] with ω hrc1 hrc2 hq
        have hfun := node_eq_of_isRightContinuous_eq_on_rationals (β := ℝ≥0∞)
          (f := fun t => Z t ω) (g := fun t => ENNReal.ofReal (Zr0 t ω)) hrc1 hrc2 (fun q => hq q)
        intro t
        exact congrFun hfun t
      have hZr0_nonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Zr0 t ω := by
        have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, 0 ≤ Zr0 (q : ℝ≥0) ω := by
          refine ae_all_iff.mpr fun q => ?_
          have hc : 0 ≤ᵐ[P] P[ζr | 𝓕 (q : ℝ≥0)] :=
            condExp_nonneg (Filter.Eventually.of_forall hζr_nonneg)
          filter_upwards [hZr0.version (q : ℝ≥0), hc] with ω h1 h2
          rw [h1]
          exact h2
        filter_upwards [hZr0.isRightContinuous, hrat] with ω hrc hq
        exact node_nonneg_of_isRightContinuous_of_rationals hrc hq
      have hle_real : ∀ᵐ ω ∂P, ∀ t, Mr0 t ω - B t ω ≤ Zr0 t ω := by
        filter_upwards [hle_B, hM_all, hZ_all, hZr0_nonneg] with ω hleω hMω hZω hZr0nn
        intro t
        have h := hleω t
        rw [hMω t, hZω t] at h
        have hB0t : 0 ≤ B t ω := by
          have hb := hBmono ω (zero_le : (0 : ℝ≥0) ≤ t)
          change B 0 ω ≤ B t ω at hb
          rwa [hB0 ω] at hb
        have hZr0t : 0 ≤ Zr0 t ω := hZr0nn t
        have hsum : ENNReal.ofReal (Zr0 t ω) + ENNReal.ofReal (B t ω) =
            ENNReal.ofReal (Zr0 t ω + B t ω) := (ENNReal.ofReal_add hZr0t hB0t).symm
        rw [hsum] at h
        have hreal : Mr0 t ω ≤ Zr0 t ω + B t ω :=
          (ENNReal.ofReal_le_ofReal_iff (add_nonneg hZr0t hB0t)).mp h
        linarith
      have hBreg_ae : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ B t ω) ∨
          ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ B t ω :=
        hBreg.imp (fun h => Filter.Eventually.of_forall h)
          (fun h => Filter.Eventually.of_forall h)
      have hgoal_B := eLpNorm_terminalValue_le_of_times (P := P) (𝓕 := 𝓕)
        h𝓕 h1014 hBpred (Filter.Eventually.of_forall hB0mono) hBreg_ae hintB
        hζr_int (Filter.Eventually.of_forall hζr_nonneg) hMr0 hZr0 hle_real hp
      have hζeq : eLpNorm ζr p P = eLpNorm ζ p P := by
        rw [node_eLpNorm_ennreal_eq hζ hp0 hp_top,
          node_eLpNorm_real_eq_of_nonneg (Filter.Eventually.of_forall hζr_nonneg) hζr_meas hp0 hp_top]
        congr 1
        apply lintegral_congr_ae
        filter_upwards [hζ_ofReal] with ω hω
        rw [hω, ENNReal.ofReal_rpow_of_nonneg (hζr_nonneg ω) ENNReal.toReal_nonneg]
      rw [hL, ← hζeq]
      exact hgoal_B

/-- [kallenberg2021], Proposition 10.20, second remark, with conditional expectations in `[0, ∞]`.
-/
theorem potential_le_condLExp_iSup [𝓕.IsRightContinuous]
    (_h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {M Z : ℝ≥0 → Ω → ℝ≥0∞} (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t])
    (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hZ : ∀ t, Z t =ᵐ[P] P⁻[fun ω ↦ ⨆ s, (M s ω - ENNReal.ofReal (A s ω)) | 𝓕 t])
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω) := by
  classical
  let β : Ω → ℝ≥0∞ := fun ω => ⨆ s : ℝ≥0, (M s ω - ENNReal.ofReal (A s ω))
  have hfixed (t : ℝ≥0) : ∀ᵐ ω ∂P, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω) := by
    let f : Ω → ℝ≥0∞ := P⁻[terminalValue A | 𝓕 t]
    have hf_meas : Measurable[𝓕 t] f := measurable_condLExp _ P _
    have hAt_meas : Measurable[𝓕 t] (fun ω => ENNReal.ofReal (A t ω)) :=
      ENNReal.measurable_ofReal.comp (hA.adapted t)
    have hsub_meas : Measurable[𝓕 t] (fun ω => f ω - ENNReal.ofReal (A t ω)) :=
      hf_meas.sub hAt_meas
    have hsub_le_beta : (fun ω => f ω - ENNReal.ofReal (A t ω)) ≤ᵐ[P] β := by
      filter_upwards [hM t] with ω hω
      have hω' : M t ω = f ω := hω
      rw [← hω']
      exact le_iSup (fun s : ℝ≥0 => (M s ω - ENNReal.ofReal (A s ω))) t
    have hmono := condLExp_mono (mΩ := 𝓕 t) (P := P) hsub_le_beta
    have hself : P⁻[(fun ω => f ω - ENNReal.ofReal (A t ω)) | 𝓕 t] =
        fun ω => f ω - ENNReal.ofReal (A t ω) :=
      condLExp_eq_self (𝓕.le t) P hsub_meas
    have hle : (fun ω => f ω - ENNReal.ofReal (A t ω)) ≤ᵐ[P] P⁻[β | 𝓕 t] := by
      simpa only [hself] using hmono
    filter_upwards [hM t, hZ t, hle] with ω hMω hZω hleω
    have hMω' : M t ω = f ω := hMω
    have hZω' : Z t ω = P⁻[β | 𝓕 t] ω := hZω
    have hineq : f ω - ENNReal.ofReal (A t ω) ≤ P⁻[β | 𝓕 t] ω := hleω
    have htsub : f ω ≤ P⁻[β | 𝓕 t] ω + ENNReal.ofReal (A t ω) :=
      (tsub_le_iff_right).mp hineq
    rw [hMω', hZω']
    exact htsub
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω ≤ Z (q : ℝ≥0) ω + ENNReal.ofReal (A (q : ℝ≥0) ω) :=
    ae_all_iff.mpr fun q => hfixed (q : ℝ≥0)
  have hA_rc : ∀ ω, IsRightContinuous fun t : ℝ≥0 => ENNReal.ofReal (A t ω) :=
    fun ω => (hA.isRightContinuous ω).continuous_comp ENNReal.continuous_ofReal
  filter_upwards [hrat, hMrc, hZrc] with ω hq hrcM hrcZ
  intro t
  obtain ⟨u, hgt, hlim⟩ := node_exists_antitone_nnrat_gt t
  have hu : Tendsto (fun n : ℕ => (u n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hgt⟩
  have hMlim : Tendsto (fun n : ℕ => M (u n : ℝ≥0) ω) atTop (𝓝 (M t ω)) :=
    (hrcM t).tendsto.comp hu
  have hZlim : Tendsto (fun n : ℕ => Z (u n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) :=
    (hrcZ t).tendsto.comp hu
  have hAlim : Tendsto (fun n : ℕ => ENNReal.ofReal (A (u n : ℝ≥0) ω)) atTop
      (𝓝 (ENNReal.ofReal (A t ω))) :=
    (hA_rc ω t).tendsto.comp hu
  exact le_of_tendsto_of_tendsto hMlim (hZlim.add hAlim)
    (Filter.Eventually.of_forall fun n => hq (u n))

omit [IsProbabilityMeasure P] in
private theorem node_stronglyMeasurable_of_ae_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {f g : Ω → ℝ} {t : ℝ≥0} (hf : StronglyMeasurable[𝓕 t] f) (h : f =ᵐ[P] g) :
    StronglyMeasurable[𝓕 t] g := by
  refine Measurable.stronglyMeasurable fun B hB => ?_
  have h1 : MeasurableSet[𝓕 t] {ω | f ω ≠ g ω} := h𝓕.measurableSet_of_null t _ (ae_iff.1 h)
  have h2 : MeasurableSet[𝓕 t] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 h))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω
    · simp [hω]
    · simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

omit [IsProbabilityMeasure P] in
private lemma node_beta_eq_betaRat [𝓕.IsRightContinuous]
    (_h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω => (terminalValue A ω).toReal) M) :
    (fun ω => ⨆ t : ℝ≥0, ‖M t ω - A t ω‖ₑ) =ᵐ[P]
      fun ω => ⨆ q : ℚ≥0, ‖M (q : ℝ≥0) ω - A (q : ℝ≥0) ω‖ₑ := by
  filter_upwards [hM.isRightContinuous] with ω hrcM
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨u, hgt, hlim⟩ := node_exists_antitone_nnrat_gt t
    have hu : Tendsto (fun n : ℕ => (u n : ℝ≥0)) atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hgt⟩
    have hMlim : Tendsto (fun n : ℕ => M (u n : ℝ≥0) ω) atTop (𝓝 (M t ω)) :=
      (hrcM t).tendsto.comp hu
    have hAlim : Tendsto (fun n : ℕ => A (u n : ℝ≥0) ω) atTop (𝓝 (A t ω)) :=
      (hA.isRightContinuous ω t).tendsto.comp hu
    have hlimnorm : Tendsto (fun n : ℕ => ‖M (u n : ℝ≥0) ω - A (u n : ℝ≥0) ω‖ₑ) atTop
        (𝓝 (‖M t ω - A t ω‖ₑ)) :=
      (continuous_enorm.tendsto _).comp (hMlim.sub hAlim)
    have hle : ∀ n : ℕ, ‖M (u n : ℝ≥0) ω - A (u n : ℝ≥0) ω‖ₑ ≤
        ⨆ q : ℚ≥0, ‖M (q : ℝ≥0) ω - A (q : ℝ≥0) ω‖ₑ := fun n =>
      le_iSup (fun q : ℚ≥0 => ‖M (q : ℝ≥0) ω - A (q : ℝ≥0) ω‖ₑ) (u n)
    exact le_of_tendsto hlimnorm (Filter.Eventually.of_forall hle)
  · exact iSup_le fun q => le_iSup (fun t : ℝ≥0 => ‖M t ω - A t ω‖ₑ) (q : ℝ≥0)

/-- [kallenberg2021], Proposition 10.20, second remark, assuming Theorem 10.14 as a hypothesis. -/
theorem potential_le_condExp_iSup_of_times [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (h1014 : ∀ σ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 σ →
      [IsPredictableTime 𝓕 P σ, IsStronglyPredictable 𝓕 (timeProcess σ),
        ∀ M : ℝ≥0 → Ω → ℝ, IsBoundedCadlagMartingale 𝓕 P M →
          ∫ ω, stoppedValueWithTop (fun t ω ↦ pathJump (fun s ↦ M s ω) t) (fun _ ↦ 0) σ ω ∂P = 0].TFAE)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M) :
    (∫⁻ ω, ⨆ t, ‖M t ω - A t ω‖ₑ ∂P < ∞ →
      ∀ Z : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (⨆ t, ‖M t ω - A t ω‖ₑ).toReal) Z →
        ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) ∧
      (IsStronglyPredictable 𝓕 A → ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (terminalValue A) p P ≤ p * eLpNorm (fun ω ↦ ⨆ t, ‖M t ω - A t ω‖ₑ) p P) := by
  classical
  let β : Ω → ℝ≥0∞ := fun ω => ⨆ t : ℝ≥0, ‖M t ω - A t ω‖ₑ
  let βR : Ω → ℝ≥0∞ := fun ω => ⨆ q : ℚ≥0, ‖M (q : ℝ≥0) ω - A (q : ℝ≥0) ω‖ₑ
  have hβ_eq : β =ᵐ[P] βR := node_beta_eq_betaRat (P := P) h𝓕 hA hM
  have hβR_meas : Measurable βR := by
    refine Measurable.iSup fun q : ℚ≥0 => ?_
    have hMq : StronglyMeasurable[𝓕 (q : ℝ≥0)] (M (q : ℝ≥0)) :=
      node_stronglyMeasurable_of_ae_eq h𝓕 stronglyMeasurable_condExp (hM.version (q : ℝ≥0)).symm
    have hMq_amb : Measurable (M (q : ℝ≥0)) :=
      (hMq.mono (𝓕.le (q : ℝ≥0))).measurable
    have hAq_amb : Measurable (A (q : ℝ≥0)) :=
      (Measurable.mono (hA.adapted (q : ℝ≥0)) (𝓕.le (q : ℝ≥0)) (le_refl _))
    exact (hMq_amb.sub hAq_amb).enorm
  have hAinf_meas : Measurable (terminalValue A) :=
    node_measurable_terminalValue hA.adapted hA.mono
  have hfinA : ∀ᵐ ω ∂P, terminalValue A ω ≠ ∞ :=
    (ae_lt_top hAinf_meas (ne_of_lt hint)).mono fun ω hω => ne_of_lt hω
  have hAinf_int : Integrable (fun ω => (terminalValue A ω).toReal) P :=
    node_integrable_toReal_terminalValue hA.adapted hA.mono hint
  have hAt_int (t : ℝ≥0) : Integrable (A t) P := by
    have hAnonneg : ∀ ω, 0 ≤ A t ω := fun ω => by
      rw [← hA.zero ω]
      exact hA.mono ω bot_le
    have hAt_meas : Measurable (A t) :=
      Measurable.mono (hA.adapted t) (𝓕.le t) (le_refl _)
    refine Integrable.mono_nonneg (g := fun ω => (terminalValue A ω).toReal) hAinf_int
      hAt_meas.aestronglyMeasurable (Filter.Eventually.of_forall hAnonneg) ?_
    filter_upwards [hfinA] with ω hω
    have hof : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
      le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
    have hof' : ENNReal.ofReal (A t ω) ≤ ENNReal.ofReal ((terminalValue A ω).toReal) := by
      calc ENNReal.ofReal (A t ω) ≤ terminalValue A ω := hof
        _ = ENNReal.ofReal ((terminalValue A ω).toReal) := (ENNReal.ofReal_toReal hω).symm
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hof'
  -- consequence for a fixed stopping time
  have hcond_fixed (hβint : ∫⁻ ω, β ω ∂P < ∞) (Z : ℝ≥0 → Ω → ℝ)
      (hZ : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (⨆ t, ‖M t ω - A t ω‖ₑ).toReal) Z)
      (t : ℝ≥0) : ∀ᵐ ω ∂P, M t ω - A t ω ≤ Z t ω := by
    have hβR_int : ∫⁻ ω, βR ω ∂P < ∞ := by
      rw [← lintegral_congr_ae hβ_eq]; exact hβint
    have hβR_lt : ∀ᵐ ω ∂P, βR ω < ∞ := ae_lt_top hβR_meas (ne_of_lt hβR_int)
    have hβ_lt : ∀ᵐ ω ∂P, β ω < ∞ := by
      filter_upwards [hβR_lt, hβ_eq] with ω hlt heq
      rw [heq]; exact hlt
    let ζR : Ω → ℝ := fun ω => (βR ω).toReal
    have hζR_meas : Measurable ζR := hβR_meas.ennreal_toReal
    have hζR_nonneg : ∀ ω, 0 ≤ ζR ω := fun _ => ENNReal.toReal_nonneg
    have hζR_int : Integrable ζR P := by
      refine ⟨hζR_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      have hEq : ∀ᵐ ω ∂P, ‖ζR ω‖ₑ = βR ω := by
        filter_upwards [hβR_lt] with ω hω
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hζR_nonneg ω), ENNReal.ofReal_toReal (ne_of_lt hω)]
      calc ∫⁻ ω, ‖ζR ω‖ₑ ∂P = ∫⁻ ω, βR ω ∂P := lintegral_congr_ae hEq
        _ < ∞ := hβR_int
    have hM_t_meas : StronglyMeasurable[𝓕 t] (M t) :=
      node_stronglyMeasurable_of_ae_eq h𝓕 stronglyMeasurable_condExp (hM.version t).symm
    have hAt_measF : Measurable[𝓕 t] (A t) := hA.adapted t
    have hdiff_meas : StronglyMeasurable[𝓕 t] (fun ω => M t ω - A t ω) :=
      hM_t_meas.sub hAt_measF.stronglyMeasurable
    have hMt_int : Integrable (M t) P := by
      have hc : Integrable (P[(fun ω => (terminalValue A ω).toReal) | 𝓕 t]) P :=
        integrable_condExp
      exact hc.congr (hM.version t).symm
    have hdiff_int : Integrable (fun ω => M t ω - A t ω) P := hMt_int.sub (hAt_int t)
    have hdiff_le : (fun ω => M t ω - A t ω) ≤ᵐ[P] ζR := by
      filter_upwards [hβ_eq, hβR_lt] with ω hβω hfinβR
      have hle : ‖M t ω - A t ω‖ₑ ≤ β ω :=
        le_iSup (fun s : ℝ≥0 => ‖M s ω - A s ω‖ₑ) t
      have hleR : ‖M t ω - A t ω‖ₑ ≤ βR ω := by rw [hβω] at hle; exact hle
      have hto : (‖M t ω - A t ω‖ₑ).toReal = |M t ω - A t ω| := by
        rw [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
      have hle_to : |M t ω - A t ω| ≤ ζR ω := by
        rw [← hto]
        exact ENNReal.toReal_mono (ne_of_lt hfinβR) hleR
      exact (le_abs_self _).trans hle_to
    have hself : P[(fun ω => M t ω - A t ω) | 𝓕 t] = fun ω => M t ω - A t ω :=
      condExp_of_stronglyMeasurable (𝓕.le t) hdiff_meas hdiff_int
    have hmono : P[(fun ω => M t ω - A t ω) | 𝓕 t] ≤ᵐ[P] P[ζR | 𝓕 t] :=
      condExp_mono hdiff_int hζR_int hdiff_le
    have hζ_eq : (fun ω => (⨆ s, ‖M s ω - A s ω‖ₑ).toReal) =ᵐ[P] ζR := by
      filter_upwards [hβ_eq] with ω hω
      simp [β, βR, ζR, hω]
    have hZ' : Z t =ᵐ[P] P[ζR | 𝓕 t] :=
      (hZ.version t).trans (condExp_congr_ae (μ := P) (m := 𝓕 t) hζ_eq)
    filter_upwards [hmono, hZ'] with ω h1 h2
    rw [hself] at h1
    exact h1.trans_eq h2.symm
  constructor
  · intro hβint Z hZ
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω - A (q : ℝ≥0) ω ≤ Z (q : ℝ≥0) ω :=
      ae_all_iff.mpr fun q => hcond_fixed hβint Z hZ (q : ℝ≥0)
    filter_upwards [hrat, hM.isRightContinuous, hZ.isRightContinuous] with ω hq hrcM hrcZ
    intro t
    obtain ⟨u, hgt, hlim⟩ := node_exists_antitone_nnrat_gt t
    have hu : Tendsto (fun n : ℕ => (u n : ℝ≥0)) atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hgt⟩
    have hMlim : Tendsto (fun n : ℕ => M (u n : ℝ≥0) ω - A (u n : ℝ≥0) ω) atTop
        (𝓝 (M t ω - A t ω)) :=
      ((hrcM t).tendsto.comp hu).sub ((hA.isRightContinuous ω t).tendsto.comp hu)
    have hZlim : Tendsto (fun n : ℕ => Z (u n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) :=
      (hrcZ t).tendsto.comp hu
    exact le_of_tendsto_of_tendsto hMlim hZlim (Filter.Eventually.of_forall fun n => hq (u n))
  · intro hpred p hp
    by_cases hp_top : p = ⊤
    · subst p
      by_cases hβzero : eLpNorm β ⊤ P = 0
      · have hβ_ae0 : β =ᵐ[P] 0 :=
          (eLpNorm_eq_zero_iff (by simp : (⊤ : ℝ≥0∞) ≠ 0)).mp hβzero
        have hM0_zero : M 0 =ᵐ[P] 0 := by
          filter_upwards [hβ_ae0] with ω hβω
          have hsup0 : β ω = 0 := hβω
          have hM0eq : ‖M 0 ω - A 0 ω‖ₑ = 0 := by
            have hle0 : ‖M 0 ω - A 0 ω‖ₑ ≤ 0 := by
              rw [← hsup0]
              exact le_iSup (fun t : ℝ≥0 => ‖M t ω - A t ω‖ₑ) 0
            exact le_antisymm hle0 bot_le
          have hM0A0 : M 0 ω - A 0 ω = 0 := enorm_eq_zero.mp hM0eq
          rw [hA.zero ω, sub_zero] at hM0A0
          exact hM0A0
        have hTVint0 : ∫⁻ ω, terminalValue A ω ∂P = 0 := by
          have hM0_int : Integrable (M 0) P := by
            have hc : Integrable (P[(fun ω => (terminalValue A ω).toReal) | 𝓕 0]) P := integrable_condExp
            exact hc.congr (hM.version 0).symm
          have hInt0 : ∫ ω, M 0 ω ∂P = 0 := by
            have h := integral_congr_ae hM0_zero
            simpa using h
          have hEq : ∫ ω, M 0 ω ∂P = ∫ ω, (terminalValue A ω).toReal ∂P := by
            calc ∫ ω, M 0 ω ∂P = ∫ ω, P[(fun ω => (terminalValue A ω).toReal) | 𝓕 0] ω ∂P :=
                  integral_congr_ae (hM.version 0)
              _ = ∫ ω, (terminalValue A ω).toReal ∂P :=
                  integral_condExp (μ := P) (m := 𝓕 0) (m₀ := m)
                    (f := fun ω => (terminalValue A ω).toReal) (𝓕.le 0)
          have ha0 : ∫ ω, (terminalValue A ω).toReal ∂P = 0 := by rw [← hEq]; exact hInt0
          have ha_ae : (fun ω => (terminalValue A ω).toReal) =ᵐ[P] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun ω => ENNReal.toReal_nonneg) hAinf_int).mp ha0
          have hTVzero : terminalValue A =ᵐ[P] 0 := by
            filter_upwards [ha_ae, hfinA] with ω haω hfinω
            calc terminalValue A ω = ENNReal.ofReal ((terminalValue A ω).toReal) :=
                  (ENNReal.ofReal_toReal hfinω).symm
              _ = ENNReal.ofReal 0 := by rw [show (terminalValue A ω).toReal = 0 from haω]
              _ = 0 := by simp
          have hTV_meas : Measurable (terminalValue A) := hAinf_meas
          calc ∫⁻ ω, terminalValue A ω ∂P = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae hTVzero
            _ = 0 := by simp
        have hTVzero : terminalValue A =ᵐ[P] 0 :=
          (lintegral_eq_zero_iff hAinf_meas).mp hTVint0
        have hL0 : eLpNorm (terminalValue A) ⊤ P = 0 := eLpNorm_eq_zero_of_ae_zero hTVzero
        rw [hL0, hβzero]
        simp
      · rw [ENNReal.top_mul hβzero]
        exact le_top
    · have hp0 : p ≠ 0 := by intro h; subst h; norm_num at hp
      by_cases hβtop : eLpNorm β p P = ⊤
      · rw [hβtop, ENNReal.mul_top hp0]
        exact le_top
      · have hβlt : eLpNorm β p P < ∞ := lt_top_iff_ne_top.mpr hβtop
        have hβLp : ∫⁻ ω, β ω ^ p.toReal ∂P < ∞ := by
          have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (μ := P) hp0 hp_top hβlt
          simpa only [enorm_eq_self] using h
        have hβ_le_add : ∀ ω, β ω ≤ 1 + β ω ^ p.toReal := by
          intro ω
          by_cases hx : β ω ≤ 1
          · exact hx.trans (le_add_of_nonneg_right zero_le)
          · have hx1 : 1 ≤ β ω := le_of_not_ge hx
            have hp1r : (1 : ℝ) ≤ p.toReal := by
              have := ENNReal.toReal_mono hp_top hp
              simpa using this
            exact (ENNReal.le_rpow_self_of_one_le hx1 hp1r).trans (le_add_of_nonneg_left zero_le)
        have hβint : ∫⁻ ω, β ω ∂P < ∞ := by
          have hle1 : ∫⁻ ω, β ω ∂P ≤ 1 + ∫⁻ ω, β ω ^ p.toReal ∂P := by
            calc ∫⁻ ω, β ω ∂P ≤ ∫⁻ ω, (1 + β ω ^ p.toReal) ∂P := lintegral_mono hβ_le_add
              _ = ∫⁻ ω, (1 : ℝ≥0∞) ∂P + ∫⁻ ω, β ω ^ p.toReal ∂P :=
                  lintegral_add_left measurable_const _
              _ = 1 + ∫⁻ ω, β ω ^ p.toReal ∂P := by simp
          exact lt_of_le_of_lt hle1 (ENNReal.add_lt_top.mpr ⟨by simp, hβLp⟩)
        have hβR_int : ∫⁻ ω, βR ω ∂P < ∞ := by
          rw [← lintegral_congr_ae hβ_eq]; exact hβint
        have hβR_lt : ∀ᵐ ω ∂P, βR ω < ∞ := ae_lt_top hβR_meas (ne_of_lt hβR_int)
        let ζR : Ω → ℝ := fun ω => (βR ω).toReal
        have hζR_meas : Measurable ζR := hβR_meas.ennreal_toReal
        have hζR_nonneg : ∀ ω, 0 ≤ ζR ω := fun _ => ENNReal.toReal_nonneg
        have hζR_int : Integrable ζR P := by
          refine ⟨hζR_meas.aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_enorm]
          have hEq : ∀ᵐ ω ∂P, ‖ζR ω‖ₑ = βR ω := by
            filter_upwards [hβR_lt] with ω hω
            rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hζR_nonneg ω), ENNReal.ofReal_toReal (ne_of_lt hω)]
          calc ∫⁻ ω, ‖ζR ω‖ₑ ∂P = ∫⁻ ω, βR ω ∂P := lintegral_congr_ae hEq
            _ < ∞ := hβR_int
        obtain ⟨Z, hZ⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) h𝓕 hζR_int).1
        have hζ_eq : (fun ω => (⨆ t, ‖M t ω - A t ω‖ₑ).toReal) =ᵐ[P] ζR := by
          filter_upwards [hβ_eq] with ω hω
          simp [β, βR, ζR, hω]
        have hZ_zeta : IsRightContinuousCondExpProcess 𝓕 P (fun ω => (⨆ t, ‖M t ω - A t ω‖ₑ).toReal) Z := by
          refine ⟨fun t => ?_, hZ.isRightContinuous⟩
          exact (hZ.version t).trans (condExp_congr_ae (μ := P) (m := 𝓕 t) hζ_eq).symm
        have hle_t := hcond_fixed hβint Z hZ_zeta
        have hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω := by
          have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω - A (q : ℝ≥0) ω ≤ Z (q : ℝ≥0) ω :=
            ae_all_iff.mpr fun q => hle_t (q : ℝ≥0)
          filter_upwards [hrat, hM.isRightContinuous, hZ.isRightContinuous] with ω hq hrcM hrcZ
          intro t
          obtain ⟨u, hgt, hlim⟩ := node_exists_antitone_nnrat_gt t
          have hu : Tendsto (fun n : ℕ => (u n : ℝ≥0)) atTop (𝓝[>] t) :=
            tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hgt⟩
          have hMlim : Tendsto (fun n : ℕ => M (u n : ℝ≥0) ω - A (u n : ℝ≥0) ω) atTop
              (𝓝 (M t ω - A t ω)) :=
            ((hrcM t).tendsto.comp hu).sub ((hA.isRightContinuous ω t).tendsto.comp hu)
          have hZlim : Tendsto (fun n : ℕ => Z (u n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) :=
            (hrcZ t).tendsto.comp hu
          exact le_of_tendsto_of_tendsto hMlim hZlim (Filter.Eventually.of_forall fun n => hq (u n))
        have hmonoA : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t => A t ω :=
          Filter.Eventually.of_forall fun ω => ⟨hA.zero ω, hA.mono ω⟩
        have hregA : (∀ᵐ ω ∂P, IsRightContinuous fun t => A t ω) ∨
            ∀ᵐ ω ∂P, IsLeftContinuous fun t => A t ω :=
          Or.inl (Filter.Eventually.of_forall hA.isRightContinuous)
        have hgoal := eLpNorm_terminalValue_le_of_times (P := P) (𝓕 := 𝓕)
          h𝓕 h1014 hpred hmonoA hregA hint hζR_int
          (Filter.Eventually.of_forall hζR_nonneg) hM hZ hle hp
        have hζeq : eLpNorm ζR p P = eLpNorm β p P := by
          rw [node_eLpNorm_real_eq_of_nonneg (Filter.Eventually.of_forall hζR_nonneg) hζR_meas hp0 hp_top,
            ← eLpNorm_congr_ae hβ_eq.symm]
          rw [node_eLpNorm_ennreal_eq hβR_meas hp0 hp_top]
          congr 1
          apply lintegral_congr_ae
          filter_upwards [hβR_lt] with ω hω
          calc ENNReal.ofReal (ζR ω ^ p.toReal)
              = ENNReal.ofReal (((βR ω).toReal) ^ p.toReal) := rfl
            _ = (ENNReal.ofReal ((βR ω).toReal)) ^ p.toReal :=
                (ENNReal.ofReal_rpow_of_nonneg (hζR_nonneg ω) ENNReal.toReal_nonneg).symm
            _ = βR ω ^ p.toReal := by rw [ENNReal.ofReal_toReal (ne_of_lt hω)]
        rw [← hζeq]
        exact hgoal

private lemma node_pathMeasure_Iic {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) (q : ℝ≥0) :
    pathMeasure (fun t ↦ A t ω) (Set.Iic q) = ENNReal.ofReal (A q ω) := by
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  have hset : Set.Iic q = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 q := by
    ext y
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hy
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hy⟩
    · rintro (rfl | ⟨_, hy⟩)
      · exact zero_le
      · exact hy
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 q) := by
    rw [Set.disjoint_left]
    intro y hy0 hy
    rw [Set.mem_singleton_iff] at hy0
    exact (ne_of_gt hy.1) hy0
  rw [hset, measure_union hdisj measurableSet_Ioc, hspec.2.1 0,
    pathJump_zero, ENNReal.ofReal_zero, zero_add, hspec.1 0 q, hA.zero ω, sub_zero]

private lemma node_pathMeasure_univ_eq_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) :
    pathMeasure (fun t ↦ A t ω) Set.univ = terminalValue A ω := by
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  rw [hspec.2.2]
  simp [terminalValue, hA.zero ω]

private lemma node_pathMeasure_Ioi_eq_terminalValue_sub {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) (t : ℝ≥0) :
    pathMeasure (fun s ↦ A s ω) (Set.Ioi t) = terminalValue A ω - ENNReal.ofReal (A t ω) := by
  have hspec := pathMeasure_spec (hA.mono ω) (hA.isRightContinuous ω)
  have hmeas : MeasurableSet (Set.Iic t) := measurableSet_Iic
  have hcompl : (Set.Iic t)ᶜ = Set.Ioi t := by ext s; simp
  rw [← hcompl]
  have hIic := node_pathMeasure_Iic hA ω t
  have hfin : pathMeasure (fun s ↦ A s ω) (Set.Iic t) ≠ ∞ := by
    rw [hIic]; exact ENNReal.ofReal_ne_top
  rw [measure_compl hmeas hfin, node_pathMeasure_univ_eq_terminalValue hA ω, hIic]

private lemma node_stieltjesLIntegral_Ioi_indicator {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsIncreasingProcess 𝓕 Y) (t : ℝ≥0) (F : Set Ω) (ω : Ω) :
    stieltjesLIntegral (fun s ω => (Set.Ioi t ×ˢ F).indicator (fun _ => (1 : ℝ≥0∞)) (s, ω)) Y ω =
      F.indicator (fun ω => terminalValue Y ω - ENNReal.ofReal (Y t ω)) ω := by
  classical
  unfold stieltjesLIntegral
  by_cases hωF : ω ∈ F
  · have hfun : (fun s : ℝ≥0 => (Set.Ioi t ×ˢ F).indicator (fun _ => (1 : ℝ≥0∞)) (s, ω)) =
        (Set.Ioi t).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext s
      simp [Set.indicator, hωF]
    rw [hfun, lintegral_indicator measurableSet_Ioi]
    simp only [lintegral_one]
    rw [Measure.restrict_apply_univ, node_pathMeasure_Ioi_eq_terminalValue_sub hY ω t, Set.indicator_of_mem hωF]
  · have hfun : (fun s : ℝ≥0 => (Set.Ioi t ×ˢ F).indicator (fun _ => (1 : ℝ≥0∞)) (s, ω)) =
        fun _ => (0 : ℝ≥0∞) := by
      funext s
      simp [Set.indicator, hωF]
    rw [hfun]
    simp [Set.indicator_of_notMem hωF]

section Final

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 10.20 (Garsia, Neveu), for integrable variables. Let `A` be a
predictable process with `A_0 = 0`, nondecreasing, and right-continuous or left-continuous, and let
`ζ ≥ 0`. Let `M` and `Z` be right-continuous versions of `E(A_∞ | 𝓕 t)` and `E(ζ | 𝓕 t)`. Condition
(4) is that, almost surely, `M_t - A_t ≤ Z_t` for all `t` together. Then `‖A_∞‖_p ≤ p ‖ζ‖_p` for
`p ≥ 1`. For `p = ∞` the right side is `∞`, unless `ζ = 0`. -/
theorem eLpNorm_terminalValue_le (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hpred : IsStronglyPredictable 𝓕 A)
    (hmono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)
    (hreg : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) ∨ ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ A t ω)
    (hint : HasIntegrableLimit P A) {ζ : Ω → ℝ} (hζ : Integrable ζ P) (hζ0 : 0 ≤ᵐ[P] ζ) {M Z : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M) (hZ : IsRightContinuousCondExpProcess 𝓕 P ζ Z)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm ζ p P :=
  eLpNorm_terminalValue_le_of_times h𝓕 (fun _ ↦ isPredictableTime_tfae h𝓕) hpred hmono hreg hint hζ hζ0 hM hZ hle hp

/-- [kallenberg2021], Proposition 10.20, with no integrability: the conditional expectations are
taken in `[0, ∞]`, and condition (4) is written `M_t ≤ Z_t + A_t`, almost surely for all `t`
together, for right-continuous versions `M`, `Z` with values in `[0, ∞]`. -/
theorem eLpNorm_terminalValue_le_of_condLExp (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable 𝓕 A) (hmono : ∀ᵐ ω ∂P, A 0 ω = 0 ∧ Monotone fun t ↦ A t ω)
    (hreg : (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) ∨ ∀ᵐ ω ∂P, IsLeftContinuous fun t ↦ A t ω)
    {ζ : Ω → ℝ≥0∞} (hζ : Measurable ζ) {M Z : ℝ≥0 → Ω → ℝ≥0∞} (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t])
    (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) (hZ : ∀ t, Z t =ᵐ[P] P⁻[ζ | 𝓕 t])
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω)
    (hle : ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (terminalValue A) p P ≤ p * eLpNorm ζ p P :=
  eLpNorm_terminalValue_le_of_condLExp_of_times h𝓕 (fun _ ↦ isPredictableTime_tfae h𝓕) hpred hmono hreg hζ hM hMrc hZ hZrc hle hp

/-- [kallenberg2021], Proposition 10.20, second remark: let `A` be an integrable increasing process,
let `M` be a right-continuous version of `E(A_∞ | 𝓕 t)`, so that `M - A` is the super-martingale on
the left of (4), and let `ζ = sup_t |M_t - A_t|`. If `ζ` is integrable, then (4) holds with this
`ζ`. If `A` is predictable, then `‖A_∞‖_p ≤ p ‖ζ‖_p` for `p ≥ 1`, whether `ζ` is integrable or not.
-/
theorem potential_le_condExp_iSup (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A)
    (hint : HasIntegrableLimit P A) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M) :
    (∫⁻ ω, ⨆ t, ‖M t ω - A t ω‖ₑ ∂P < ∞ →
      ∀ Z : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (⨆ t, ‖M t ω - A t ω‖ₑ).toReal) Z →
        ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) ∧
      (IsStronglyPredictable 𝓕 A → ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (terminalValue A) p P ≤ p * eLpNorm (fun ω ↦ ⨆ t, ‖M t ω - A t ω‖ₑ) p P) :=
  potential_le_condExp_iSup_of_times h𝓕 (fun _ ↦ isPredictableTime_tfae h𝓕) hA hint hM

end Final

section Compensator

variable [𝓕.IsRightContinuous]

/-- For a nondecreasing process, its terminal value is the supremum over the natural times. -/
private lemma node_terminalValue_eq_iSup_nat {A : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone fun t ↦ A t ω) :
    terminalValue A = fun ω => ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
  funext ω
  apply le_antisymm
  · refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (ENNReal.ofReal_le_ofReal (hmono ω hn)).trans
      (le_iSup (fun n : ℕ => ENNReal.ofReal (A (n : ℝ≥0) ω)) n)
  · exact iSup_le fun n => le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) (n : ℝ≥0)

/-- The increasing process underlying a compensator is locally integrable: intersect the localizing
sequences of `A` and of the local martingale `X - A`, and use that the stopped difference has mean
`0`. -/
private lemma node_hasLocallyIntegrableLimit_of_isCompensator (_h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A) :
    HasLocallyIntegrableLimit 𝓕 P X := by
  obtain ⟨τ', hτ'seq, hτ'Aint⟩ := hA.hasLocallyIntegrableLimit
  obtain ⟨τ, hτseq, hτmart⟩ := hA.isLocalMartingale.exists_localizing
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n => min (τ n) (τ' n)
  have hρseq : IsLocalizingSequence 𝓕 ρ P := hτseq.min hτ'seq
  refine ⟨ρ, hρseq, fun n => ?_⟩
  have hAρint : HasIntegrableLimit P (stoppedProcess A (ρ n)) :=
    node_hasIntegrableLimit_stoppedProcess_of_le hA.isIncreasingProcess (fun ω => min_le_right _ _)
      (hτ'Aint n)
  let M : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - A t ω
  have hMrc : ∀ ω, IsRightContinuous fun t => M t ω :=
    fun ω => (hX.isRightContinuous ω).sub (hA.isIncreasingProcess.isRightContinuous ω)
  have hMAadapted : Adapted 𝓕 M := hX.adapted.sub hA.isIncreasingProcess.adapted
  have hMstop : StronglyAdapted 𝓕 (stoppedProcess M (ρ n)) :=
    node_stronglyAdapted_stoppedProcess_of_rightContinuous hMAadapted hMrc (hρseq.isStoppingTime n)
  have hM0 : (fun t ω => stoppedProcess M (τ n) t ω - M 0 ω) = stoppedProcess M (τ n) := by
    funext t ω
    simp [M, hX.zero ω, hA.isIncreasingProcess.zero ω]
  have hMmart : Martingale (stoppedProcess M (τ n)) 𝓕 P := by
    rw [← hM0]
    exact hτmart n
  have hMρ : Martingale (stoppedProcess M (ρ n)) 𝓕 P :=
    node_martingale_stoppedProcess_of_le (hρseq.isStoppingTime n) (fun ω => min_le_left _ _)
      hMstop hMmart hMrc
  have hsub_eq : stoppedProcess M (ρ n) =
      fun t ω => stoppedProcess X (ρ n) t ω - stoppedProcess A (ρ n) t ω :=
    node_stoppedProcess_sub X A (ρ n)
  have hint_eq (t : ℝ≥0) :
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess X (ρ n) t ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (ρ n) t ω) ∂P := by
    have hMint : Integrable (stoppedProcess M (ρ n) t) P := hMρ.integrable t
    have hAint_t : Integrable (stoppedProcess A (ρ n) t) P :=
      node_integrable_stoppedProcess hA.isIncreasingProcess (hρseq.isStoppingTime n) hAρint t
    have hsum_int : Integrable (fun ω => stoppedProcess M (ρ n) t ω + stoppedProcess A (ρ n) t ω) P :=
      hMint.add hAint_t
    have hXint_t : Integrable (stoppedProcess X (ρ n) t) P := by
      refine hsum_int.congr (Filter.Eventually.of_forall fun ω => ?_)
      have hpt := congrFun (congrFun hsub_eq t) ω
      change stoppedProcess M (ρ n) t ω + stoppedProcess A (ρ n) t ω =
        stoppedProcess X (ρ n) t ω
      rw [hpt]
      ring
    have hMmean : ∫ ω, stoppedProcess M (ρ n) t ω ∂P = 0 := by
      have hset := hMρ.setIntegral_eq (i := 0) (j := t) (zero_le : (0 : ℝ≥0) ≤ t) (s := Set.univ)
        MeasurableSet.univ
      simp only [setIntegral_univ] at hset
      rw [← hset]
      have h0 : stoppedProcess M (ρ n) 0 = fun _ => (0 : ℝ) := by
        funext ω
        simp [stoppedProcess, M, hX.zero ω, hA.isIncreasingProcess.zero ω]
      rw [h0]
      simp
    have hreal_eq : ∫ ω, stoppedProcess X (ρ n) t ω ∂P =
        ∫ ω, stoppedProcess A (ρ n) t ω ∂P := by
      have h1 : ∫ ω, stoppedProcess M (ρ n) t ω ∂P =
          ∫ ω, (stoppedProcess X (ρ n) t ω - stoppedProcess A (ρ n) t ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards with ω
        exact congrFun (congrFun hsub_eq t) ω
      rw [h1, integral_sub hXint_t hAint_t] at hMmean
      linarith
    have hXnn : 0 ≤ᵐ[P] stoppedProcess X (ρ n) t :=
      Filter.Eventually.of_forall fun ω => node_stoppedProcess_nonneg hX (ρ n) t ω
    have hAnn : 0 ≤ᵐ[P] stoppedProcess A (ρ n) t :=
      Filter.Eventually.of_forall fun ω =>
        node_stoppedProcess_nonneg hA.isIncreasingProcess (ρ n) t ω
    rw [← ofReal_integral_eq_lintegral_ofReal hXint_t hXnn,
      ← ofReal_integral_eq_lintegral_ofReal hAint_t hAnn, hreal_eq]
  have hXmeas (k : ℕ) : Measurable fun ω => ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) :=
    ENNReal.measurable_ofReal.comp
      ((node_measurable_stoppedProcess_of_rightContinuous hX.adapted hX.isRightContinuous
        (hρseq.isStoppingTime n) (k : ℝ≥0)).mono (𝓕.le (k : ℝ≥0)) le_rfl)
  have hmonoX : ∀ ω, Monotone fun t => stoppedProcess X (ρ n) t ω :=
    fun ω s t hst => node_stoppedProcess_mono hX (ρ n) hst ω
  have hmonoSeq : Monotone fun k : ℕ => fun ω =>
      ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) := by
    intro k m hkm ω
    apply ENNReal.ofReal_le_ofReal
    exact hmonoX ω (by exact_mod_cast hkm)
  unfold HasIntegrableLimit
  calc
    ∫⁻ ω, terminalValue (stoppedProcess X (ρ n)) ω ∂P
        = ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) ∂P := by
            rw [node_terminalValue_eq_iSup_nat hmonoX]
    _ = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedProcess X (ρ n) (k : ℝ≥0) ω) ∂P :=
            lintegral_iSup hXmeas hmonoSeq
    _ = ⨆ k : ℕ, ∫⁻ ω, ENNReal.ofReal (stoppedProcess A (ρ n) (k : ℝ≥0) ω) ∂P := by
            congr 1
            funext k
            exact hint_eq (k : ℝ≥0)
    _ ≤ ∫⁻ ω, terminalValue (stoppedProcess A (ρ n)) ω ∂P := by
            refine iSup_le fun k => ?_
            exact lintegral_mono fun ω =>
              le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (stoppedProcess A (ρ n) t ω)) (k : ℝ≥0)
    _ < ∞ := hAρint

/-- Dual projection for a compensator: for `F ∈ 𝓕 t`, the integrals of `A_∞ - A_t` and `X_∞ - X_t`
over `F` agree. -/
private lemma node_lintegral_eq_Ioi_indicator_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A)
    (t : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[𝓕 t] F) :
    ∫⁻ ω in F, (terminalValue A ω - ENNReal.ofReal (A t ω)) ∂P =
    ∫⁻ ω in F, (terminalValue X ω - ENNReal.ofReal (X t ω)) ∂P := by
  have hXloc : HasLocallyIntegrableLimit 𝓕 P X :=
    node_hasLocallyIntegrableLimit_of_isCompensator h𝓕 hX hA
  have hiff := isCompensator_iff_lintegral_eq (P := P) (𝓕 := 𝓕) h𝓕 hX hXloc
    hA.isIncreasingProcess hA.hasLocallyIntegrableLimit hA.isPredictable
  have hV := hiff.mp hA
  let V : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω => (Set.Ioi t ×ˢ F).indicator (fun _ => (1 : ℝ≥0∞)) (s, ω)
  have hVpred : Measurable[𝓕.predictable] (Function.uncurry V) := by
    change Measurable[𝓕.predictable] ((Set.Ioi t ×ˢ F).indicator fun _ => (1 : ℝ≥0∞))
    exact Measurable.indicator measurable_const
      (measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) hF)
  have hEq := hV V hVpred
  have hFm : MeasurableSet F := 𝓕.le t F hF
  have hcoalX : ∫⁻ ω, stieltjesLIntegral V X ω ∂P =
      ∫⁻ ω in F, (terminalValue X ω - ENNReal.ofReal (X t ω)) ∂P := by
    rw [← lintegral_indicator hFm]
    exact lintegral_congr fun ω => node_stieltjesLIntegral_Ioi_indicator hX t F ω
  have hcoalA : ∫⁻ ω, stieltjesLIntegral V A ω ∂P =
      ∫⁻ ω in F, (terminalValue A ω - ENNReal.ofReal (A t ω)) ∂P := by
    rw [← lintegral_indicator hFm]
    exact lintegral_congr fun ω => node_stieltjesLIntegral_Ioi_indicator hA.isIncreasingProcess t F ω
  rw [← hcoalA, ← hcoalX]
  exact hEq.symm

/-- If the increasing process `X` has an integrable limit and `A` is its compensator, then `A` has
an integrable limit. -/
private lemma node_hasIntegrableLimit_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A)
    (hXint : HasIntegrableLimit P X) : HasIntegrableLimit P A := by
  have h := node_lintegral_eq_Ioi_indicator_of_isCompensator h𝓕 hX hA 0 (F := Set.univ)
    MeasurableSet.univ
  simp only [hA.isIncreasingProcess.zero, hX.zero, ENNReal.ofReal_zero, tsub_zero,
    setLIntegral_univ] at h
  unfold HasIntegrableLimit at hXint ⊢
  rwa [h]

/-- Condition (4) at a fixed time, for the compensator of an increasing process: use the dual
projection to identify `E(A_∞ - A_t | 𝓕 t)` and `E(X_∞ - X_t | 𝓕 t)`. -/
private lemma node_condLExp_fixed_le_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A)
    {M Z : ℝ≥0 → Ω → ℝ≥0∞} (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t])
    (hZ : ∀ t, Z t =ᵐ[P] P⁻[terminalValue X | 𝓕 t]) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω) := by
  classical
  let fA : Ω → ℝ≥0∞ := terminalValue A
  let fX : Ω → ℝ≥0∞ := terminalValue X
  let a : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (A t ω)
  let x : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (X t ω)
  let gA : Ω → ℝ≥0∞ := fun ω => fA ω - a ω
  let gX : Ω → ℝ≥0∞ := fun ω => fX ω - x ω
  have ha_meas : Measurable[𝓕 t] a :=
    ENNReal.measurable_ofReal.comp (hA.isIncreasingProcess.adapted t)
  have ha_meas_amb : Measurable a := ha_meas.mono (𝓕.le t) le_rfl
  have ha_le : ∀ ω, a ω ≤ fA ω := fun ω =>
    le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
  have hfA_eq : fA =ᵐ[P] gA + a :=
    Filter.Eventually.of_forall fun ω => (tsub_add_cancel_of_le (ha_le ω)).symm
  have hcondA : P⁻[fA | 𝓕 t] =ᵐ[P] P⁻[gA | 𝓕 t] + a := by
    calc
      P⁻[fA | 𝓕 t] =ᵐ[P] P⁻[gA + a | 𝓕 t] := condLExp_congr_ae hfA_eq
      _ =ᵐ[P] P⁻[gA | 𝓕 t] + P⁻[a | 𝓕 t] :=
        condLExp_add_right (mΩ := 𝓕 t) (P := P) gA ha_meas_amb.aemeasurable
      _ =ᵐ[P] P⁻[gA | 𝓕 t] + a := by rw [condLExp_eq_self (X := a) (𝓕.le t) P ha_meas]
  have hcondAX : P⁻[gA | 𝓕 t] =ᵐ[P] P⁻[gX | 𝓕 t] := by
    refine ae_eq_condLExp₀ (mΩ := 𝓕 t) (𝓕.le t) (P := P) gX ?_ ?_
    · exact (measurable_condLExp (𝓕 t) P gA).aemeasurable
    · intro s hs
      rw [setLIntegral_condLExp (𝓕.le t) P gA hs]
      exact node_lintegral_eq_Ioi_indicator_of_isCompensator h𝓕 hX hA t hs
  have hmonoX : P⁻[gX | 𝓕 t] ≤ᵐ[P] P⁻[fX | 𝓕 t] :=
    condLExp_mono (mΩ := 𝓕 t) (P := P)
      (Filter.Eventually.of_forall fun _ => tsub_le_self)
  have hmain : ∀ᵐ ω ∂P, P⁻[fA | 𝓕 t] ω ≤ P⁻[fX | 𝓕 t] ω + a ω := by
    filter_upwards [hcondA, hcondAX, hmonoX] with ω h1 h2 h3
    calc P⁻[fA | 𝓕 t] ω = P⁻[gA | 𝓕 t] ω + a ω := h1
      _ = P⁻[gX | 𝓕 t] ω + a ω := by rw [h2]
      _ ≤ P⁻[fX | 𝓕 t] ω + a ω := add_le_add h3 le_rfl
  filter_upwards [hM t, hmain, hZ t] with ω hMω hmainω hZω
  calc M t ω = P⁻[fA | 𝓕 t] ω := hMω
    _ ≤ P⁻[fX | 𝓕 t] ω + a ω := hmainω
    _ = Z t ω + ENNReal.ofReal (A t ω) := by rw [← hZω]

/-- [kallenberg2021], Proposition 10.20, last remark, with no integrability: for the compensator `A`
of an increasing process `X`, condition (4), written `M_t ≤ Z_t + A_t`, holds with `ζ = X_∞`, almost
surely for all `t` together, for right-continuous versions `M` of `E(A_∞ | 𝓕 t)` and `Z` of
`E(X_∞ | 𝓕 t)` with values in `[0, ∞]`. -/
theorem potential_le_condLExp_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A) {M Z : ℝ≥0 → Ω → ℝ≥0∞}
    (hM : ∀ t, M t =ᵐ[P] P⁻[terminalValue A | 𝓕 t]) (hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hZ : ∀ t, Z t =ᵐ[P] P⁻[terminalValue X | 𝓕 t]) (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂P, ∀ t, M t ω ≤ Z t ω + ENNReal.ofReal (A t ω) := by
  have hfixed := node_condLExp_fixed_le_of_isCompensator h𝓕 hX hA hM hZ
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, M (q : ℝ≥0) ω ≤ Z (q : ℝ≥0) ω + ENNReal.ofReal (A (q : ℝ≥0) ω) :=
    ae_all_iff.mpr fun q => hfixed (q : ℝ≥0)
  have hA_rc : ∀ ω, IsRightContinuous fun t : ℝ≥0 => ENNReal.ofReal (A t ω) :=
    fun ω => (hA.isIncreasingProcess.isRightContinuous ω).continuous_comp ENNReal.continuous_ofReal
  filter_upwards [hrat, hMrc, hZrc] with ω hq hrcM hrcZ
  intro t
  obtain ⟨u, hgt, hlim⟩ := node_exists_antitone_nnrat_gt t
  have hu : Tendsto (fun n : ℕ => (u n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall hgt⟩
  have hMlim : Tendsto (fun n : ℕ => M (u n : ℝ≥0) ω) atTop (𝓝 (M t ω)) :=
    (hrcM t).tendsto.comp hu
  have hZlim : Tendsto (fun n : ℕ => Z (u n : ℝ≥0) ω) atTop (𝓝 (Z t ω)) :=
    (hrcZ t).tendsto.comp hu
  have hAlim : Tendsto (fun n : ℕ => ENNReal.ofReal (A (u n : ℝ≥0) ω)) atTop
      (𝓝 (ENNReal.ofReal (A t ω))) :=
    (hA_rc ω t).tendsto.comp hu
  exact le_of_tendsto_of_tendsto hMlim (hZlim.add hAlim)
    (Filter.Eventually.of_forall fun n => hq (u n))

/-- In the integrable case, condition (4) with `ζ = X_∞` for the compensator `A` of `X`: reduce to
the `[0, ∞]`-valued statement by applying `ENNReal.ofReal` to right-continuous versions of the
conditional expectations. -/
private lemma node_condExp_le_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P)
    {X A : ℝ≥0 → Ω → ℝ} (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A)
    (hXint : HasIntegrableLimit P X) {M Z : ℝ≥0 → Ω → ℝ}
    (hM : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M)
    (hZ : IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue X ω).toReal) Z) :
    ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω := by
  have hAint : HasIntegrableLimit P A :=
    node_hasIntegrableLimit_of_isCompensator h𝓕 hX hA hXint
  let a : Ω → ℝ := fun ω => (terminalValue A ω).toReal
  let z : Ω → ℝ := fun ω => (terminalValue X ω).toReal
  have hAmeas : Measurable (terminalValue A) :=
    node_measurable_terminalValue hA.isIncreasingProcess.adapted hA.isIncreasingProcess.mono
  have hXmeas : Measurable (terminalValue X) :=
    node_measurable_terminalValue hX.adapted hX.mono
  have hAfin : ∀ᵐ ω ∂P, terminalValue A ω ≠ ∞ :=
    (ae_lt_top hAmeas (ne_of_lt hAint)).mono fun ω hω => ne_of_lt hω
  have hXfin : ∀ᵐ ω ∂P, terminalValue X ω ≠ ∞ :=
    (ae_lt_top hXmeas (ne_of_lt hXint)).mono fun ω hω => ne_of_lt hω
  have hAint_real : Integrable a P :=
    node_integrable_toReal_terminalValue hA.isIncreasingProcess.adapted
      hA.isIncreasingProcess.mono hAint
  have hXint_real : Integrable z P :=
    node_integrable_toReal_terminalValue hX.adapted hX.mono hXint
  have hTV_A : terminalValue A =ᵐ[P] fun ω => ENNReal.ofReal (a ω) := by
    filter_upwards [hAfin] with ω hω
    exact (ENNReal.ofReal_toReal hω).symm
  have hTV_X : terminalValue X =ᵐ[P] fun ω => ENNReal.ofReal (z ω) := by
    filter_upwards [hXfin] with ω hω
    exact (ENNReal.ofReal_toReal hω).symm
  let M' : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => ENNReal.ofReal (M t ω)
  let Z' : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => ENNReal.ofReal (Z t ω)
  have ha_nonneg : 0 ≤ᵐ[P] a := Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hz_nonneg : 0 ≤ᵐ[P] z := Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hM' : ∀ t, M' t =ᵐ[P] P⁻[terminalValue A | 𝓕 t] := by
    intro t
    have h1 : P⁻[terminalValue A | 𝓕 t] =ᵐ[P] fun ω => ENNReal.ofReal (P[a | 𝓕 t] ω) := by
      calc
        P⁻[terminalValue A | 𝓕 t] =ᵐ[P] P⁻[(fun ω => ENNReal.ofReal (a ω)) | 𝓕 t] :=
          condLExp_congr_ae (mΩ := 𝓕 t) (P := P) hTV_A
        _ =ᵐ[P] fun ω => ENNReal.ofReal (P[a | 𝓕 t] ω) :=
          condLExp_ofReal (𝓕 t) hAint_real ha_nonneg
    have h2 : M' t =ᵐ[P] fun ω => ENNReal.ofReal (P[a | 𝓕 t] ω) :=
      (hM.version t).fun_comp ENNReal.ofReal
    exact h2.trans h1.symm
  have hZ' : ∀ t, Z' t =ᵐ[P] P⁻[terminalValue X | 𝓕 t] := by
    intro t
    have h1 : P⁻[terminalValue X | 𝓕 t] =ᵐ[P] fun ω => ENNReal.ofReal (P[z | 𝓕 t] ω) := by
      calc
        P⁻[terminalValue X | 𝓕 t] =ᵐ[P] P⁻[(fun ω => ENNReal.ofReal (z ω)) | 𝓕 t] :=
          condLExp_congr_ae (mΩ := 𝓕 t) (P := P) hTV_X
        _ =ᵐ[P] fun ω => ENNReal.ofReal (P[z | 𝓕 t] ω) :=
          condLExp_ofReal (𝓕 t) hXint_real hz_nonneg
    have h2 : Z' t =ᵐ[P] fun ω => ENNReal.ofReal (P[z | 𝓕 t] ω) :=
      (hZ.version t).fun_comp ENNReal.ofReal
    exact h2.trans h1.symm
  have hM'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M' t ω :=
    hM.isRightContinuous.mono fun ω hω =>
      hω.continuous_comp ENNReal.continuous_ofReal
  have hZ'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => Z' t ω :=
    hZ.isRightContinuous.mono fun ω hω =>
      hω.continuous_comp ENNReal.continuous_ofReal
  have hle_enn : ∀ᵐ ω ∂P, ∀ t, M' t ω ≤ Z' t ω + ENNReal.ofReal (A t ω) :=
    potential_le_condLExp_of_isCompensator (P := P) (𝓕 := 𝓕) h𝓕 hX hA hM' hM'rc hZ' hZ'rc
  have hZ_nonneg : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω := by
    have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, 0 ≤ Z (q : ℝ≥0) ω := by
      refine ae_all_iff.mpr fun q => ?_
      have hc : 0 ≤ᵐ[P] P[z | 𝓕 (q : ℝ≥0)] := condExp_nonneg hz_nonneg
      filter_upwards [hZ.version (q : ℝ≥0), hc] with ω h1 h2
      rw [h1]
      exact h2
    filter_upwards [hZ.isRightContinuous, hrat] with ω hrc hq
    exact node_nonneg_of_isRightContinuous_of_rationals hrc hq
  filter_upwards [hle_enn, hZ_nonneg] with ω hleω hZnn
  intro t
  have hA_nonneg : 0 ≤ A t ω := by
    have h := hA.isIncreasingProcess.mono ω (zero_le : (0 : ℝ≥0) ≤ t)
    change A 0 ω ≤ A t ω at h
    rwa [hA.isIncreasingProcess.zero ω] at h
  have hsum : ENNReal.ofReal (Z t ω) + ENNReal.ofReal (A t ω) =
      ENNReal.ofReal (Z t ω + A t ω) :=
    (ENNReal.ofReal_add (hZnn t) hA_nonneg).symm
  have hreal : M t ω ≤ Z t ω + A t ω := by
    have h := hleω t
    change ENNReal.ofReal (M t ω) ≤ ENNReal.ofReal (Z t ω) + ENNReal.ofReal (A t ω) at h
    rw [hsum] at h
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hZnn t) hA_nonneg)).mp h
  linarith

omit [IsProbabilityMeasure P] in
/-- The `eLpNorm` of a finite almost surely `[0, ∞]`-valued function agrees with the `eLpNorm` of
its real-valued representative. -/
private lemma node_eLpNorm_toReal_eq {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ᵐ ω ∂P, f ω ≠ ∞) (p : ℝ≥0∞) :
    eLpNorm (fun ω => (f ω).toReal) p P = eLpNorm f p P := by
  have hrm : AEStronglyMeasurable (fun ω => (f ω).toReal) P :=
    hf.ennreal_toReal.aestronglyMeasurable
  have hfm : AEStronglyMeasurable f P := hf.aestronglyMeasurable
  have hnorm : ∀ᵐ ω ∂P, ‖(f ω).toReal‖ₑ = ‖f ω‖ₑ := by
    filter_upwards [hfin] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, enorm_eq_self]
  apply le_antisymm
  · simpa using eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := P) (c := 1) hrm
      (hnorm.mono fun ω hω => by rw [hω]; simp) p
  · simpa using eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := P) (c := 1) hfm
      (hnorm.mono fun ω hω => by rw [← hω]; simp) p

/-- [kallenberg2021], Proposition 10.20, last remark: let `A` be the compensator of an increasing
process `X`. If `X` is integrable, then so is `A`, and (4) holds with `ζ = X_∞`. In all cases
`‖A_∞‖_p ≤ p ‖X_∞‖_p` for `p ≥ 1`. -/
theorem potential_le_condExp_of_isCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X A : ℝ≥0 → Ω → ℝ}
    (hX : IsIncreasingProcess 𝓕 X) (hA : IsCompensator 𝓕 P X A) :
    (HasIntegrableLimit P X → HasIntegrableLimit P A ∧
      ∀ M Z : ℝ≥0 → Ω → ℝ, IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue A ω).toReal) M →
        IsRightContinuousCondExpProcess 𝓕 P (fun ω ↦ (terminalValue X ω).toReal) Z → ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm (terminalValue A) p P ≤ p * eLpNorm (terminalValue X) p P := by
  constructor
  · intro hXint
    exact ⟨node_hasIntegrableLimit_of_isCompensator h𝓕 hX hA hXint,
      fun M Z hM hZ => node_condExp_le_of_isCompensator h𝓕 hX hA hXint hM hZ⟩
  · intro p hp
    by_cases htop : eLpNorm (terminalValue X) p P = ∞
    · have hp0 : p ≠ 0 := by
        intro h; subst h; simp at hp
      rw [htop, ENNReal.mul_top hp0]
      exact le_top
    · have hXmeas : Measurable (terminalValue X) :=
        node_measurable_terminalValue hX.adapted hX.mono
      have hXint : HasIntegrableLimit P X := by
        unfold HasIntegrableLimit
        have hle1 : eLpNorm (terminalValue X) 1 P ≤ eLpNorm (terminalValue X) p P :=
          eLpNorm_le_eLpNorm_of_exponent_le hp
        have h1 : eLpNorm (terminalValue X) 1 P = ∫⁻ ω, terminalValue X ω ∂P := by
          rw [eLpNorm_one_eq_lintegral_enorm hXmeas.aestronglyMeasurable]
          simp [enorm_eq_self]
        rw [h1] at hle1
        exact lt_of_le_of_lt hle1 (lt_top_iff_ne_top.mpr htop)
      have hAint : HasIntegrableLimit P A :=
        node_hasIntegrableLimit_of_isCompensator h𝓕 hX hA hXint
      have hAint_real : Integrable (fun ω => (terminalValue A ω).toReal) P :=
        node_integrable_toReal_terminalValue hA.isIncreasingProcess.adapted
          hA.isIncreasingProcess.mono hAint
      have hXint_real : Integrable (fun ω => (terminalValue X ω).toReal) P :=
        node_integrable_toReal_terminalValue hX.adapted hX.mono hXint
      obtain ⟨M, hM⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) (𝓕 := 𝓕) h𝓕 hAint_real).1
      obtain ⟨Z, hZ⟩ := (exists_isRightContinuousCondExpProcess_and_unique (P := P) (𝓕 := 𝓕) h𝓕 hXint_real).1
      have hle : ∀ᵐ ω ∂P, ∀ t, M t ω - A t ω ≤ Z t ω :=
        node_condExp_le_of_isCompensator h𝓕 hX hA hXint hM hZ
      have hmain := eLpNorm_terminalValue_le (P := P) (𝓕 := 𝓕) h𝓕 hA.isPredictable
        (Filter.Eventually.of_forall fun ω =>
          ⟨hA.isIncreasingProcess.zero ω, hA.isIncreasingProcess.mono ω⟩)
        (Or.inl (Filter.Eventually.of_forall hA.isIncreasingProcess.isRightContinuous))
        hAint hXint_real (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        hM hZ hle hp
      have hζeq : eLpNorm (fun ω => (terminalValue X ω).toReal) p P =
          eLpNorm (terminalValue X) p P :=
        node_eLpNorm_toReal_eq hXmeas
          ((ae_lt_top hXmeas (ne_of_lt hXint)).mono fun ω hω => ne_of_lt hω) p
      rwa [hζeq] at hmain

end Compensator

end Kallenberg.Internal.Compensator
