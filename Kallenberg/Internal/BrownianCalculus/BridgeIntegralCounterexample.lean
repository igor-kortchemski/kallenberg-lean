/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeReflection
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeDecomposition
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results: the ordinary integrals for a Brownian bridge need not exist

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Invariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Integrals over `(0, 1]` with respect to `lebesgueNNReal` -/

section Reflection

private lemma reflVec_sq_eq (r : ℝ≥0) :
    reflVec r ^ 2 = (eUnit r - normalizedSymWeightNNReal r) ^ 2 / reflDenom := by
  unfold reflVec
  rw [div_pow, Real.sq_sqrt reflDenom_pos.le]

private lemma integral_reflVec_sq_eq_one :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, reflVec r ^ 2 ∂lebesgueNNReal = 1 := by
  have hfun : (fun r : ℝ≥0 => reflVec r ^ 2) =
      fun r => reflDenom⁻¹ * (eUnit r - normalizedSymWeightNNReal r) ^ 2 := by
    funext r
    rw [reflVec_sq_eq]
    ring
  rw [hfun]
  rw [integral_const_mul]
  change reflDenom⁻¹ * reflDenom = 1
  field_simp [reflDenom_pos.ne']

private lemma integral_reflVec_eq_zero :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, reflVec r ∂lebesgueNNReal = 0 := by
  have hfun : reflVec = fun r : ℝ≥0 => (Real.sqrt reflDenom)⁻¹ * (eUnit r - normalizedSymWeightNNReal r) := by
    funext r; unfold reflVec; ring
  rw [hfun]
  rw [integral_const_mul]
  rw [integral_sub integrableOn_eUnit integrableOn_fNN, integral_eUnit_eq_zero,
    integral_fNN_eq_zero]
  ring

private lemma integrableOn_reflVec_sq :
    IntegrableOn (fun r : ℝ≥0 => reflVec r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have hfun : (fun r : ℝ≥0 => reflVec r ^ 2) =
      fun r => reflDenom⁻¹ * (eUnit r - normalizedSymWeightNNReal r) ^ 2 := by
    funext r
    rw [reflVec_sq_eq]
    ring
  rw [hfun]
  exact integrableOn_eUnit_sub_fNN_sq.const_mul _

private lemma integrableOn_reflVec :
    IntegrableOn reflVec (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  have hfun : reflVec = fun r : ℝ≥0 => (Real.sqrt reflDenom)⁻¹ * (eUnit r - normalizedSymWeightNNReal r) := by
    funext r; unfold reflVec; ring
  rw [hfun]
  exact (integrableOn_eUnit.sub integrableOn_fNN).const_mul _

end Reflection

section ReflectionAlgebra

private lemma integrableOn_eProc_sq (t : I) :
    IntegrableOn (fun r : ℝ≥0 => centeredIndicatorProcess t r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  refine integrableOn_unitIoc_of_bound (C := 1) ((measurable_eProc t).pow_const 2) zero_le_one fun r => ?_
  have h : |centeredIndicatorProcess t r| ≤ 1 := abs_eProc_le_one t r
  have h1 : 0 ≤ |centeredIndicatorProcess t r| := abs_nonneg _
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_abs (centeredIndicatorProcess t r), sq_nonneg (1 - |centeredIndicatorProcess t r|)]

private lemma integrableOn_eProc_mul_reflVec (t : I) :
    IntegrableOn (fun r : ℝ≥0 => centeredIndicatorProcess t r * reflVec r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_mul_of_sq (measurable_eProc t) measurable_reflVec (integrableOn_eProc_sq t)
    integrableOn_reflVec_sq

private lemma integrableOn_eProc_mul (s t : I) :
    IntegrableOn (fun r : ℝ≥0 => centeredIndicatorProcess s r * centeredIndicatorProcess t r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_mul_of_sq (measurable_eProc s) (measurable_eProc t) (integrableOn_eProc_sq s)
    (integrableOn_eProc_sq t)

private lemma enorm_sq_eq_enorm_pow_two (x : ℝ) : ‖x ^ 2‖ₑ = ‖x‖ₑ ^ (2 : ℕ) := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg x), abs_of_nonneg (sq_nonneg x), sq_abs]

private lemma measurability_of_memLp {f : ℝ≥0 → ℝ} (hm : Measurable f)
    (h : ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖f r‖ₑ ^ (2 : ℕ) ∂lebesgueNNReal < ∞) :
    MemLp f 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ r, ‖f r ^ 2‖ₑ ∂(lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) < ∞
  have hcongr : ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖f r ^ 2‖ₑ ∂lebesgueNNReal =
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖f r‖ₑ ^ (2 : ℕ) ∂lebesgueNNReal := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => enorm_sq_eq_enorm_pow_two (f r)
  rwa [hcongr]

private lemma memLp_eProc (t : I) :
    MemLp (centeredIndicatorProcess t) 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := by
  refine measurability_of_memLp (measurable_eProc t) ?_
  have h := (integrableOn_eProc_sq t).2
  change ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖centeredIndicatorProcess t r ^ 2‖ₑ ∂lebesgueNNReal < ∞ at h
  refine lt_of_eq_of_lt ?_ h
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
    (enorm_sq_eq_enorm_pow_two (centeredIndicatorProcess t r)).symm

private lemma memLp_reflVec :
    MemLp reflVec 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := by
  refine measurability_of_memLp measurable_reflVec ?_
  have h := integrableOn_reflVec_sq.2
  change ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖reflVec r ^ 2‖ₑ ∂lebesgueNNReal < ∞ at h
  refine lt_of_eq_of_lt ?_ h
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
    (enorm_sq_eq_enorm_pow_two (reflVec r)).symm

private lemma integral_eUnit_mul_fNN_eq :
    (∫ r in Set.Ioc (0 : ℝ≥0) 1, eUnit r * normalizedSymWeightNNReal r ∂lebesgueNNReal) =
      1 - reflDenom / 2 := by
  have hd : reflDenom =
      1 - 2 * (∫ r in Set.Ioc (0 : ℝ≥0) 1, eUnit r * normalizedSymWeightNNReal r ∂lebesgueNNReal) + 1 := by
    unfold reflDenom
    have hfun : (fun r : ℝ≥0 => (eUnit r - normalizedSymWeightNNReal r) ^ 2) =
        fun r => eUnit r ^ 2 - 2 * (eUnit r * normalizedSymWeightNNReal r) + normalizedSymWeightNNReal r ^ 2 := by
      funext r; ring
    rw [hfun]
    have hint : IntegrableOn (fun r : ℝ≥0 => eUnit r ^ 2 - 2 * (eUnit r * normalizedSymWeightNNReal r))
        (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
      integrableOn_eUnit_sq.sub (integrableOn_eUnit_mul_fNN.const_mul 2)
    rw [integral_add hint integrableOn_fNN_sq]
    rw [integral_sub integrableOn_eUnit_sq (integrableOn_eUnit_mul_fNN.const_mul 2)]
    rw [integral_const_mul]
    rw [integral_eUnit_sq_eq_one, integral_fNN_sq_eq_one]
  linarith

private lemma integral_eUnit_mul_reflVec_eq :
    (∫ r in Set.Ioc (0 : ℝ≥0) 1, eUnit r * reflVec r ∂lebesgueNNReal) =
      Real.sqrt reflDenom / 2 := by
  have hfun : (fun r : ℝ≥0 => eUnit r * reflVec r) =
      fun r => (Real.sqrt reflDenom)⁻¹ * (eUnit r ^ 2 - eUnit r * normalizedSymWeightNNReal r) := by
    funext r
    unfold reflVec
    field_simp [sqrt_reflDenom_pos.ne']
  rw [hfun, integral_const_mul]
  rw [integral_sub integrableOn_eUnit_sq integrableOn_eUnit_mul_fNN]
  rw [integral_eUnit_sq_eq_one, integral_eUnit_mul_fNN_eq]
  have hsq : Real.sqrt reflDenom * Real.sqrt reflDenom = reflDenom :=
    Real.mul_self_sqrt reflDenom_pos.le
  field_simp [sqrt_reflDenom_pos.ne']
  nlinarith [hsq]

private lemma eUnit_sub_two_mul_reflVec_eq_fNN :
    (fun r : ℝ≥0 => eUnit r -
        2 * (∫ s in Set.Ioc (0 : ℝ≥0) 1, eUnit s * reflVec s ∂lebesgueNNReal) * reflVec r) = normalizedSymWeightNNReal := by
  funext r
  rw [integral_eUnit_mul_reflVec_eq]
  unfold reflVec
  have hsq : Real.sqrt reflDenom * Real.sqrt reflDenom = reflDenom :=
    Real.mul_self_sqrt reflDenom_pos.le
  field_simp [sqrt_reflDenom_pos.ne']
  ring

end ReflectionAlgebra

section VProc

private lemma isFiniteMeasure_lebesgueNNReal_Ioc_unit :
    IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [lebesgueNNReal_Ioc_unit_eq_one]; exact ENNReal.one_ne_top)

local instance brownianBridgeCounterexampleIsFiniteMeasureIoc : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
  isFiniteMeasure_lebesgueNNReal_Ioc_unit

private lemma integrableOn_const_Ioc (c : ℝ) :
    IntegrableOn (fun _ : ℝ≥0 => c) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  integrableOn_const (C := c) (by rw [lebesgueNNReal_Ioc_unit_eq_one]; exact ENNReal.one_ne_top)

private lemma integral_const_Ioc (c : ℝ) :
    ∫ _ in Set.Ioc (0 : ℝ≥0) 1, c ∂lebesgueNNReal = c := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def, lebesgueNNReal_Ioc_unit_eq_one]
  norm_num

private lemma integrableOn_of_memLp_two {f : ℝ≥0 → ℝ}
    (hf : MemLp f 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1))) :
    IntegrableOn f (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)

private lemma integrableOn_mul_of_memLp_two {f g : ℝ≥0 → ℝ}
    (hf : MemLp f 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)))
    (hg : MemLp g 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1))) :
    IntegrableOn (fun r : ℝ≥0 => f r * g r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
  hf.integrable_mul hg

/-- The process `v_t = t + e_t - 2⟨e_t, h⟩ h`, where `h` is the reflection direction. -/
private noncomputable def vProc (t : I) (r : ℝ≥0) : ℝ :=
  (t : ℝ) + centeredIndicatorProcess t r -
    2 * (∫ s in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess t s * reflVec s ∂lebesgueNNReal) * reflVec r

private lemma measurable_vProc (t : I) : Measurable (vProc t) := by
  unfold vProc
  exact (measurable_const.add (measurable_eProc t)).sub
    (measurable_const.mul measurable_reflVec)

private lemma memLp_vProc (t : I) :
    MemLp (vProc t) 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := by
  set c : ℝ := ∫ s in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess t s * reflVec s ∂lebesgueNNReal
  have h1 : MemLp (fun r : ℝ≥0 => (t : ℝ) + centeredIndicatorProcess t r) 2
      (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    (memLp_const (t : ℝ)).add (memLp_eProc t)
  have h2 : MemLp (fun r : ℝ≥0 => (2 * c) * reflVec r) 2
      (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    memLp_reflVec.const_mul (2 * c)
  have hsub := h1.sub h2
  have hfuncomp : ((fun r : ℝ≥0 => (t : ℝ) + centeredIndicatorProcess t r) - fun r => (2 * c) * reflVec r) =
      fun r : ℝ≥0 => ((t : ℝ) + centeredIndicatorProcess t r) - (2 * c) * reflVec r := by
    funext r
    simp only [Pi.sub_apply]
  rw [hfuncomp] at hsub
  have hfun : vProc t = fun r : ℝ≥0 => ((t : ℝ) + centeredIndicatorProcess t r) - (2 * c) * reflVec r := by
    funext r
    unfold vProc
    ring
  rw [hfun]
  exact hsub

private lemma lintegral_vProc_sq_lt_top (t : I) :
    ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖vProc t r‖ₑ ^ (2 : ℕ) ∂lebesgueNNReal < ∞ := by
  have hmem := memLp_vProc t
  have hint : IntegrableOn (fun r : ℝ≥0 => vProc t r ^ 2) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    (memLp_two_iff_integrable_sq (measurable_vProc t).aestronglyMeasurable).mp hmem
  have h := hint.2
  change ∫⁻ r in Set.Ioc (0 : ℝ≥0) 1, ‖vProc t r ^ 2‖ₑ ∂lebesgueNNReal < ∞ at h
  refine lt_of_eq_of_lt ?_ h
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
    (enorm_sq_eq_enorm_pow_two (vProc t r)).symm

private lemma integral_vProc_Ioc (t : I) :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, vProc t r ∂lebesgueNNReal = (t : ℝ) := by
  set c : ℝ := ∫ s in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess t s * reflVec s ∂lebesgueNNReal
  have hfun : vProc t = fun r : ℝ≥0 => ((t : ℝ) + centeredIndicatorProcess t r) - (2 * c) * reflVec r := by
    funext r
    unfold vProc
    ring
  rw [hfun]
  have hint1 : IntegrableOn (fun r : ℝ≥0 => (t : ℝ) + centeredIndicatorProcess t r) (Set.Ioc (0 : ℝ≥0) 1)
      lebesgueNNReal :=
    (integrableOn_const_Ioc (t : ℝ)).add (integrableOn_eProc_Ioc t)
  have hint2 : IntegrableOn (fun r : ℝ≥0 => (2 * c) * reflVec r) (Set.Ioc (0 : ℝ≥0) 1)
      lebesgueNNReal :=
    (integrableOn_of_memLp_two memLp_reflVec).const_mul (2 * c)
  rw [integral_sub hint1 hint2]
  rw [integral_add (integrableOn_const_Ioc (t : ℝ)) (integrableOn_eProc_Ioc t)]
  rw [integral_const_mul, integral_reflVec_eq_zero]
  rw [integral_const_Ioc, integral_eProc_Ioc t]
  ring

private lemma integral_vProc_mul_Ioc (s t : I) :
    ∫ r in Set.Ioc (0 : ℝ≥0) 1, vProc s r * vProc t r ∂lebesgueNNReal =
      min (s : ℝ) t := by
  set cs : ℝ := ∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess s r * reflVec r ∂lebesgueNNReal
  set ct : ℝ := ∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess t r * reflVec r ∂lebesgueNNReal
  let us : ℝ≥0 → ℝ := fun r => centeredIndicatorProcess s r - (2 * cs) * reflVec r
  let ut : ℝ≥0 → ℝ := fun r => centeredIndicatorProcess t r - (2 * ct) * reflVec r
  have hint_refl : IntegrableOn reflVec (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    integrableOn_of_memLp_two memLp_reflVec
  have h_int_us : ∫ r in Set.Ioc (0 : ℝ≥0) 1, us r ∂lebesgueNNReal = 0 := by
    have hfun : us = fun r : ℝ≥0 => centeredIndicatorProcess s r - (2 * cs) * reflVec r := rfl
    rw [hfun]
    rw [integral_sub (integrableOn_eProc_Ioc s) (hint_refl.const_mul (2 * cs))]
    rw [integral_const_mul, integral_eProc_Ioc s, integral_reflVec_eq_zero]
    ring
  have h_int_ut : ∫ r in Set.Ioc (0 : ℝ≥0) 1, ut r ∂lebesgueNNReal = 0 := by
    have hfun : ut = fun r : ℝ≥0 => centeredIndicatorProcess t r - (2 * ct) * reflVec r := rfl
    rw [hfun]
    rw [integral_sub (integrableOn_eProc_Ioc t) (hint_refl.const_mul (2 * ct))]
    rw [integral_const_mul, integral_eProc_Ioc t, integral_reflVec_eq_zero]
    ring
  have h_int_us_ut : ∫ r in Set.Ioc (0 : ℝ≥0) 1, us r * ut r ∂lebesgueNNReal =
      ∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess s r * centeredIndicatorProcess t r ∂lebesgueNNReal := by
    set A : ℝ≥0 → ℝ := fun r => centeredIndicatorProcess s r * centeredIndicatorProcess t r
    set B : ℝ≥0 → ℝ := fun r => (2 * ct) * (centeredIndicatorProcess s r * reflVec r)
    set C : ℝ≥0 → ℝ := fun r => (2 * cs) * (reflVec r * centeredIndicatorProcess t r)
    set D : ℝ≥0 → ℝ := fun r => (4 * cs * ct) * (reflVec r * reflVec r)
    have hint_A : IntegrableOn A (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
      simpa [A] using integrableOn_mul_of_memLp_two (memLp_eProc s) (memLp_eProc t)
    have hint_B : IntegrableOn B (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
      have h := (integrableOn_mul_of_memLp_two (memLp_eProc s) memLp_reflVec).const_mul (2 * ct)
      simpa only [IntegrableOn, B] using h
    have hint_C : IntegrableOn C (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
      have h := (integrableOn_mul_of_memLp_two memLp_reflVec (memLp_eProc t)).const_mul (2 * cs)
      simpa only [IntegrableOn, C] using h
    have hint_D : IntegrableOn D (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
      have h := (integrableOn_mul_of_memLp_two memLp_reflVec memLp_reflVec).const_mul (4 * cs * ct)
      simpa only [IntegrableOn, D] using h
    have hfun : (fun r : ℝ≥0 => us r * ut r) = fun r => ((A r - B r) - C r) + D r := by
      funext r
      simp only [us, ut, A, B, C, D]
      ring
    rw [hfun]
    rw [integral_add (f := fun r => (A r - B r) - C r) (g := D) ((hint_A.sub hint_B).sub hint_C) hint_D]
    rw [integral_sub (f := fun r => A r - B r) (g := C) (hint_A.sub hint_B) hint_C]
    rw [integral_sub (f := A) (g := B) hint_A hint_B]
    simp only [A, B, C, D]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
    have hcomm : (∫ r in Set.Ioc (0 : ℝ≥0) 1, reflVec r * centeredIndicatorProcess t r ∂lebesgueNNReal) = ct := by
      have hfun2 : (fun r : ℝ≥0 => reflVec r * centeredIndicatorProcess t r) =
          fun r => centeredIndicatorProcess t r * reflVec r := by
        funext r; ring
      rw [hfun2]
    have hmul : (∫ r in Set.Ioc (0 : ℝ≥0) 1, reflVec r * reflVec r ∂lebesgueNNReal) = 1 := by
      have hfun2 : (fun r : ℝ≥0 => reflVec r * reflVec r) = fun r => reflVec r ^ 2 := by
        funext r; ring
      rw [hfun2]
      exact integral_reflVec_sq_eq_one
    rw [hmul, hcomm]
    have hcs : (∫ r in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess s r * reflVec r ∂lebesgueNNReal) = cs := rfl
    rw [hcs]
    ring
  have hmem_us : MemLp us 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := by
    have h := (memLp_eProc s).sub ((memLp_reflVec).const_mul (2 * cs))
    have hfuncomp : (centeredIndicatorProcess s - fun x : ℝ≥0 => 2 * cs * reflVec x) =
        fun r : ℝ≥0 => centeredIndicatorProcess s r - 2 * cs * reflVec r := by
      funext r
      simp only [Pi.sub_apply]
    rw [hfuncomp] at h
    simpa only [us] using h
  have hmem_ut : MemLp ut 2 (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := by
    have h := (memLp_eProc t).sub ((memLp_reflVec).const_mul (2 * ct))
    have hfuncomp : (centeredIndicatorProcess t - fun x : ℝ≥0 => 2 * ct * reflVec x) =
        fun r : ℝ≥0 => centeredIndicatorProcess t r - 2 * ct * reflVec r := by
      funext r
      simp only [Pi.sub_apply]
    rw [hfuncomp] at h
    simpa only [ut] using h
  have hint_us : IntegrableOn us (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    integrableOn_of_memLp_two hmem_us
  have hint_ut : IntegrableOn ut (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    integrableOn_of_memLp_two hmem_ut
  have hint_us_ut : IntegrableOn (fun r : ℝ≥0 => us r * ut r) (Set.Ioc (0 : ℝ≥0) 1)
      lebesgueNNReal :=
    integrableOn_mul_of_memLp_two hmem_us hmem_ut
  have hfun_us : vProc s = fun r : ℝ≥0 => (s : ℝ) + us r := by
    funext r; unfold vProc us; ring
  have hfun_ut : vProc t = fun r : ℝ≥0 => (t : ℝ) + ut r := by
    funext r; unfold vProc ut; ring
  have hprod : (fun r : ℝ≥0 => vProc s r * vProc t r) =
      fun r => (s : ℝ) * (t : ℝ) + ((s : ℝ) * ut r + ((t : ℝ) * us r + us r * ut r)) := by
    funext r
    rw [hfun_us, hfun_ut]
    ring
  rw [hprod]
  have h1 : IntegrableOn (fun r : ℝ≥0 => (s : ℝ) * ut r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    hint_ut.const_mul (s : ℝ)
  have h2 : IntegrableOn (fun r : ℝ≥0 => (t : ℝ) * us r) (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal :=
    hint_us.const_mul (t : ℝ)
  have h3 : IntegrableOn (fun r : ℝ≥0 => (t : ℝ) * us r + us r * ut r) (Set.Ioc (0 : ℝ≥0) 1)
      lebesgueNNReal := h2.add hint_us_ut
  have h4 : IntegrableOn (fun r : ℝ≥0 => (s : ℝ) * ut r + ((t : ℝ) * us r + us r * ut r))
      (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := h1.add h3
  rw [integral_add (integrableOn_const_Ioc ((s : ℝ) * (t : ℝ))) h4]
  rw [integral_add h1 h3]
  rw [integral_add h2 hint_us_ut]
  rw [integral_const_Ioc, integral_const_mul, integral_const_mul]
  rw [h_int_ut, h_int_us, h_int_us_ut]
  rw [integral_eProc_mul_Ioc s t]
  ring

private lemma vProc_halfPoint_eq (r : ℝ≥0) :
    vProc halfPoint r = 1 / 2 + normalizedSymWeightNNReal r / 2 := by
  unfold vProc
  have h1 : (∫ s in Set.Ioc (0 : ℝ≥0) 1, centeredIndicatorProcess halfPoint s * reflVec s ∂lebesgueNNReal) =
      (1 / 2) * (∫ s in Set.Ioc (0 : ℝ≥0) 1, eUnit s * reflVec s ∂lebesgueNNReal) := by
    have hfun : (fun s : ℝ≥0 => centeredIndicatorProcess halfPoint s * reflVec s) =
        fun s => (1 / 2) * (eUnit s * reflVec s) := by
      funext s
      unfold eUnit
      ring
    rw [hfun, integral_const_mul]
  rw [h1]
  have hhalf : (halfPoint : ℝ) = 1 / 2 := by simp [halfPoint]
  have h2 : centeredIndicatorProcess halfPoint r = eUnit r / 2 := by unfold eUnit; ring
  rw [hhalf, h2]
  have key := congrFun eUnit_sub_two_mul_reflVec_eq_fNN r
  linarith [key]

end VProc

section BadnessIntegral

private lemma measurable_bridgeDiv : Measurable bridgeDiv := by
  unfold bridgeDiv
  have h1 : Measurable fun x : ℝ => 1 - x := measurable_const.sub measurable_id
  have h2 : Measurable fun x : ℝ => 1 - Real.log (1 - x) :=
    measurable_const.sub (Real.measurable_log.comp h1)
  exact h1.inv.mul h2.inv

private lemma integrand_lower_bound_of_mem {r : ℝ≥0}
    (hr : r ∈ Set.Ioc ((1 / 2 : ℝ≥0)) 1) :
    ENNReal.ofReal ((2 * bridgeNorm)⁻¹) * ENNReal.ofReal (bridgeDiv (r : ℝ)) ≤
      ‖vProc halfPoint r‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (r : ℝ))))⁻¹ := by
  rcases eq_or_lt_of_le hr.2 with h1 | h1
  · -- r = 1
    have h1R : (r : ℝ) = 1 := by exact_mod_cast h1
    rw [h1R]
    have hbd : bridgeDiv (1 : ℝ) = 0 := by
      unfold bridgeDiv
      simp
    rw [hbd, ENNReal.ofReal_zero, mul_zero]
    exact bot_le
  · have hrR : (r : ℝ) ∈ Set.Ioo ((1 / 2 : ℝ)) 1 := by
      constructor
      · exact_mod_cast hr.1
      · exact_mod_cast h1
    have hv := vProc_halfPoint_eq r
    have hfpos : 0 < normalizedSymWeightNNReal r := fNN_pos_of_mem_half hrR
    have hvpos : 0 < vProc halfPoint r := by rw [hv]; positivity
    have hnorm : ‖vProc halfPoint r‖ₑ = ENNReal.ofReal (vProc halfPoint r) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hvpos.le]
    rw [hnorm]
    have hsqrtpos : 0 < Real.sqrt (1 - (r : ℝ)) := Real.sqrt_pos.2 (by linarith [hrR.2])
    have hinv : (ENNReal.ofReal (Real.sqrt (1 - (r : ℝ))))⁻¹ =
        ENNReal.ofReal ((Real.sqrt (1 - (r : ℝ)))⁻¹) := by
      rw [← ENNReal.ofReal_inv_of_pos hsqrtpos]
    rw [hinv]
    have hfw : normalizedSymWeightNNReal r = bridgeWeight (r : ℝ) / bridgeNorm := fNN_eq_of_mem_half hrR
    have hdiv : bridgeDiv (r : ℝ) = bridgeWeight (r : ℝ) * (Real.sqrt (1 - (r : ℝ)))⁻¹ :=
      (bridgeWeight_mul_inv_sqrt_of_mem ⟨by linarith [hrR.1], hrR.2⟩).symm
    have hvle : (2 * bridgeNorm)⁻¹ * bridgeWeight (r : ℝ) ≤ vProc halfPoint r := by
      rw [hv, hfw]
      have hdiv2 : bridgeWeight (r : ℝ) / bridgeNorm / 2 =
          bridgeWeight (r : ℝ) / (2 * bridgeNorm) := by
        field_simp [bridgeNorm_pos.ne']
      rw [hdiv2]
      have h1 : (2 * bridgeNorm)⁻¹ * bridgeWeight (r : ℝ) =
          bridgeWeight (r : ℝ) / (2 * bridgeNorm) := by ring
      rw [← h1]
      have hnonneg : 0 ≤ bridgeWeight (r : ℝ) / (2 * bridgeNorm) :=
        div_nonneg (bridgeWeight_nonneg _) (mul_pos (by norm_num) bridgeNorm_pos).le
      linarith
    have h1' : (2 * bridgeNorm)⁻¹ * bridgeDiv (r : ℝ) ≤
        vProc halfPoint r * (Real.sqrt (1 - (r : ℝ)))⁻¹ := by
      calc
        (2 * bridgeNorm)⁻¹ * bridgeDiv (r : ℝ)
            = ((2 * bridgeNorm)⁻¹ * bridgeWeight (r : ℝ)) *
                (Real.sqrt (1 - (r : ℝ)))⁻¹ := by rw [hdiv]; ring
        _ ≤ vProc halfPoint r * (Real.sqrt (1 - (r : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right hvle (inv_nonneg.mpr hsqrtpos.le)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos (by norm_num) bridgeNorm_pos).le)]
    rw [← ENNReal.ofReal_mul hvpos.le]
    exact ENNReal.ofReal_le_ofReal h1'

private lemma lintegral_vProc_halfPoint_weighted_eq_top :
    (∫⁻ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1,
      ‖vProc halfPoint r‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (r : ℝ))))⁻¹ ∂lebesgueNNReal) = ∞ := by
  have hmeas : Measurable fun r : ℝ≥0 => ENNReal.ofReal (bridgeDiv (r : ℝ)) :=
    (measurable_bridgeDiv.comp NNReal.continuous_coe.measurable).ennreal_ofReal
  have hlow : (∫⁻ r in Set.Ioc ((1 / 2 : ℝ≥0)) 1,
      ENNReal.ofReal ((2 * bridgeNorm)⁻¹) * ENNReal.ofReal (bridgeDiv (r : ℝ)) ∂lebesgueNNReal) = ∞ := by
    rw [lintegral_const_mul _ hmeas]
    rw [lintegral_ofReal_bridgeDiv_Ioc_half_eq_top]
    refine ENNReal.mul_top ?_
    rw [ENNReal.ofReal_ne_zero_iff]
    have hN := bridgeNorm_pos
    positivity
  rw [← top_le_iff, ← hlow]
  exact setLIntegral_mono' measurableSet_Ioc fun r hr => integrand_lower_bound_of_mem hr

end BadnessIntegral

/-! ### A jointly measurable continuous version of the bridge -/

section ContinuousVersion

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

private noncomputable def toUnitInterval (t : ℝ≥0) : I :=
  ⟨((min t 1 : ℝ≥0) : ℝ), ((min t 1 : ℝ≥0)).coe_nonneg,
    NNReal.coe_le_coe.mpr (min_le_right t 1)⟩

private lemma continuous_toUnitInterval : Continuous toUnitInterval := by
  refine Continuous.subtype_mk (f := fun t : ℝ≥0 ↦ ((min t 1 : ℝ≥0) : ℝ)) ?_ ?_
  fun_prop

private lemma toUnitInterval_coe (t : ℝ≥0) :
    (toUnitInterval t : ℝ) = ((min t 1 : ℝ≥0) : ℝ) := rfl

private lemma unitInterval_toNNReal_toUnitInterval (t : ℝ≥0) :
    unitInterval.toNNReal (toUnitInterval t) = min t 1 := by
  apply NNReal.coe_injective
  rw [unitInterval.coe_toNNReal, toUnitInterval_coe]

private lemma toUnitInterval_eq_self {t : ℝ≥0} (ht : t ≤ 1) : (toUnitInterval t : ℝ) = t := by
  rw [toUnitInterval_coe, min_eq_left ht]

private lemma bridgeFuture_zero_toUnitInterval (t : ℝ≥0) (ω : Ω) :
    bridgeFuture X 0 (toUnitInterval t) ω = X (min t 1) ω - (1 - ((min t 1 : ℝ≥0) : ℝ)) * X 0 ω := by
  have h1 : (1 : ℝ≥0) - 0 = 1 := tsub_zero 1
  simp only [bridgeFuture, zero_add, h1, one_mul, unitInterval_toNNReal_toUnitInterval,
    toUnitInterval_coe, NNReal.coe_zero, sub_zero, Real.sqrt_one, div_one]

omit [IsProbabilityMeasure P] in
private lemma exists_jointlyMeasurable_version (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ ω, Continuous fun t ↦ Y t ω) ∧
      Measurable (Function.uncurry Y) ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  classical
  let β₀ : I → Ω → ℝ := bridgeFuture X 0
  have hβ₀ : IsBrownianBridgeReal β₀ P := hX.isBrownianBridgeReal 0 (by norm_num)
  let G : Set Ω := {ω | Continuous fun s : I ↦ β₀ s ω} ∩
    ({ω | X 0 ω = 0} ∩ {ω | ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0})
  have hGcompl : P Gᶜ = 0 := by
    have h1 : P {ω | ¬ Continuous fun s : I ↦ β₀ s ω} = 0 := ae_iff.mp hβ₀.cont
    have h2 : P {ω | X 0 ω ≠ 0} = 0 := by
      have h := ae_iff.mp hX.zero
      simpa using h
    have h3 : P {ω | ¬ ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0} = 0 := by
      simpa [ae_iff] using hX.eq_zero
    refine measure_mono_null ?_ (measure_union_null h1 (measure_union_null h2 h3))
    intro ω hω
    simp only [G, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or] at hω ⊢
    exact hω
  have hG : MeasurableSet G := by
    have hGcompl_meas : MeasurableSet Gᶜ := h𝓕.isComplete.out' Gᶜ hGcompl
    simpa using hGcompl_meas.compl
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ G then β₀ (toUnitInterval t) ω else 0
  have hβ₀meas_toI (t : ℝ≥0) : Measurable fun ω => β₀ (toUnitInterval t) ω := by
    have h : (fun ω : Ω => β₀ (toUnitInterval t) ω) =
        fun ω => X (min t 1) ω - (1 - ((min t 1 : ℝ≥0) : ℝ)) * X 0 ω := by
      funext ω
      exact bridgeFuture_zero_toUnitInterval (X := X) t ω
    rw [h]
    exact ((hX.adapted _).mono (𝓕.le _) le_rfl).sub
      (measurable_const.mul ((hX.adapted 0).mono (𝓕.le 0) le_rfl))
  have hYm (t : ℝ≥0) : Measurable (Y t) := by
    unfold Y
    refine Measurable.ite hG ?_ measurable_const
    exact hβ₀meas_toI t
  have hYc (ω : Ω) : Continuous fun t : ℝ≥0 ↦ Y t ω := by
    by_cases hω : ω ∈ G
    · simp only [Y, hω]
      exact (hω.1).comp continuous_toUnitInterval
    · simp only [Y, hω]
      exact continuous_const
  have hYjoint : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hYc hYm
  have hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
    filter_upwards [hGcompl, hX.zero, hX.eq_zero] with ω hωG hzero heqzero t
    have hcont : Continuous fun s : I ↦ β₀ s ω := hωG.1
    have hX0 : X 0 ω = 0 := hωG.2.1
    have hXzero : ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0 := hωG.2.2
    have hY : Y t ω = β₀ (toUnitInterval t) ω := by
      simp [Y, hωG]
    rw [hY, show β₀ (toUnitInterval t) ω = bridgeFuture X 0 (toUnitInterval t) ω from rfl]
    have hβ := bridgeFuture_zero_toUnitInterval (X := X) t ω
    rw [hβ]
    rcases le_total t 1 with ht | ht
    · rw [min_eq_left ht, hX0]
      ring
    · rw [min_eq_right ht, hXzero 1 le_rfl, hXzero t ht, hX0]
      ring
  exact ⟨Y, hYm, hYc, hYjoint, hYX⟩

end ContinuousVersion

/-! ### The path measure of the identity path -/

section PathMeasureId

end PathMeasureId

/-! ### From an extended semimartingale integrand to the divergence integral -/

section SemimartingaleExtraction

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ}

private lemma pathVariationMeasure_of_formula {A Yω : ℝ≥0 → ℝ}
    (hYω : Measurable Yω)
    (hA : ∀ t : ℝ≥0, A t = -∫ s in Set.Ioc (0 : ℝ≥0) (min t 1),
      Yω s / (1 - (s : ℝ)) ∂lebesgueNNReal)
    (hint : IntegrableOn (fun s : ℝ≥0 => Yω s / (1 - (s : ℝ)))
      (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal) :
    pathVariationMeasure A =
      lebesgueNNReal.withDensity (fun s : ℝ≥0 =>
        ‖(Set.Ioc (0 : ℝ≥0) 1).indicator (fun s : ℝ≥0 => -(Yω s / (1 - (s : ℝ)))) s‖ₑ) := by
  let gω : ℝ≥0 → ℝ :=
    (Set.Ioc (0 : ℝ≥0) 1).indicator (fun s : ℝ≥0 => -(Yω s / (1 - (s : ℝ))))
  have hg_meas : Measurable gω := by
    unfold gω
    exact ((hYω.div (measurable_const.sub NNReal.continuous_coe.measurable)).neg).indicator
      measurableSet_Ioc
  have hg_int : IntegrableOn gω (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
    refine hint.neg.congr_fun ?_ measurableSet_Ioc
    intro s hs
    change -(Yω s / (1 - (s : ℝ))) = gω s
    unfold gω
    rw [Set.indicator_of_mem hs]
  have h_supp : Function.support gω ⊆ Set.Ioc (0 : ℝ≥0) 1 := by
    intro s hs
    by_contra h
    exact hs (by unfold gω; rw [Set.indicator_of_notMem h])
  have hg_global : Integrable gω lebesgueNNReal :=
    (integrableOn_iff_integrable_of_support_subset h_supp).mp hg_int
  have hv : ∀ t : ℝ≥0, IntegrableOn gω (Set.Ioc (0 : ℝ≥0) t)
      (pathVariationMeasure (fun t : ℝ≥0 => (t : ℝ))) := by
    intro t
    rw [pathVariationMeasure_coe]
    exact hg_global.integrableOn.mono_set (Set.subset_univ _)
  have hApath : A = pathIntegral gω (fun t : ℝ≥0 => (t : ℝ)) := by
    funext t
    rw [hA t, pathIntegral_coe_eq]
    unfold gω
    rw [setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioc (0 : ℝ≥0) t ∩ Set.Ioc (0 : ℝ≥0) 1 =
        Set.Ioc (0 : ℝ≥0) (min t 1) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc]
      exact ⟨fun h => ⟨h.1.1, le_min h.1.2 h.2.2⟩,
        fun h => ⟨⟨h.1, le_trans h.2 (min_le_left _ _)⟩,
          ⟨h.1, le_trans h.2 (min_le_right _ _)⟩⟩⟩
    rw [hinter, integral_neg]
  have hx : LocallyBoundedVariationOn (fun t : ℝ≥0 => (t : ℝ)) Set.univ :=
    Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone NNReal.coe_mono
  have hrc : IsRightContinuous (fun t : ℝ≥0 => (t : ℝ)) :=
    NNReal.continuous_coe.isRightContinuous
  have hvar := Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_pathIntegral hx hrc hv
  rw [pathVariationMeasure_coe] at hvar
  rw [hApath, hvar]

private lemma lintegral_pathVariationMeasure_eq_of_formula {A Yω : ℝ≥0 → ℝ}
    (hYω : Measurable Yω)
    (hA : ∀ t : ℝ≥0, A t = -∫ s in Set.Ioc (0 : ℝ≥0) (min t 1),
      Yω s / (1 - (s : ℝ)) ∂lebesgueNNReal)
    (hint : IntegrableOn (fun s : ℝ≥0 => Yω s / (1 - (s : ℝ)))
      (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal)
    {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, φ s ∂pathVariationMeasure A =
      ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1,
        φ s * ‖Yω s / (1 - (s : ℝ))‖ₑ ∂lebesgueNNReal := by
  rw [pathVariationMeasure_of_formula hYω hA hint]
  have hg_meas : Measurable (fun s : ℝ≥0 =>
      ‖(Set.Ioc (0 : ℝ≥0) 1).indicator (fun s : ℝ≥0 => -(Yω s / (1 - (s : ℝ)))) s‖ₑ) := by
    refine measurable_enorm.comp ?_
    exact ((hYω.div (measurable_const.sub NNReal.continuous_coe.measurable)).neg).indicator
      measurableSet_Ioc
  rw [setLIntegral_withDensity_eq_setLIntegral_mul lebesgueNNReal hg_meas hφ measurableSet_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  simp only [Pi.mul_apply]
  have hval : (Set.Ioc (0 : ℝ≥0) 1).indicator (fun s : ℝ≥0 => -(Yω s / (1 - (s : ℝ)))) s =
      -(Yω s / (1 - (s : ℝ))) := Set.indicator_of_mem hs _
  rw [hval, mul_comm]
  congr 1
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_neg]

private lemma ae_lintegral_vProc_mul_lt_top_of_isExtended
    (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsFiltrationBrownianBridge 𝓕 P X)
    (hExt : IsExtendedSemimartingaleIntegrand 𝓕 P X
      (fun r _ => (Set.Iic 1).indicator (fun r : ℝ≥0 => vProc halfPoint r) r)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ Measurable (Function.uncurry Y) ∧
      (∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧
      ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1,
        ‖vProc halfPoint s‖ₑ * ‖Y s ω / (1 - (s : ℝ))‖ₑ ∂lebesgueNNReal < ∞ := by
  obtain ⟨Y, hYm, -, hYjoint, hYX⟩ := exists_jointlyMeasurable_version h𝓕 hX
  obtain ⟨M, A, V', hdec, hMint, hAint, hae⟩ := hExt.exists_ae_eq
  obtain ⟨B, A₀, hdec₀, hA₀, -, -, -⟩ :=
    exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge h𝓕 hX
  obtain ⟨-, hAuniq⟩ := Kallenberg.isContinuousSemimartingaleDecomposition_unique h𝓕 hdec hdec₀
  refine ⟨Y, hYm, hYjoint, hYX, ?_⟩
  filter_upwards [hAint.lt_top, hae, hAuniq, hA₀, hYX] with ω hAintω haeω hAuniqω hA₀ω hYXω
  let Vbad : ℝ≥0 → Ω → ℝ := fun r _ =>
    (Set.Iic 1).indicator (fun r : ℝ≥0 => vProc halfPoint r) r
  have hAintω1 : (∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖V' s ω‖ₑ
      ∂pathVariationMeasure (fun t => A t ω)) < ∞ := hAintω 1
  have hae_path : ∀ᵐ s ∂pathVariationMeasure (fun t => A t ω),
      Vbad s ω = V' s ω := by
    have hle : pathVariationMeasure (fun t => A t ω) ≤
        pathMeasure (fun t => covariation 𝓕 P M M t ω) +
          pathVariationMeasure (fun t => A t ω) :=
      Measure.le_add_left le_rfl
    refine ae_mono hle ?_
    exact haeω
  have hcongr_Vbad : (∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖Vbad s ω‖ₑ
      ∂pathVariationMeasure (fun t => A t ω)) =
      ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖V' s ω‖ₑ
        ∂pathVariationMeasure (fun t => A t ω) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae_path] with s hs
    rw [hs]
  have hAint_Vbad : (∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖Vbad s ω‖ₑ
      ∂pathVariationMeasure (fun t => A t ω)) < ∞ := by
    rw [hcongr_Vbad]
    exact hAintω1
  have hYω_meas : Measurable fun s : ℝ≥0 => Y s ω :=
    hYjoint.comp (measurable_id.prodMk measurable_const)
  have hA_formula : ∀ t : ℝ≥0, A t ω = -∫ s in Set.Ioc (0 : ℝ≥0) (min t 1),
      Y s ω / (1 - (s : ℝ)) ∂lebesgueNNReal := by
    intro t
    rw [hAuniqω t, hA₀ω.2 t]
    refine congrArg Neg.neg ?_
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [hYXω s]
  have hintY : IntegrableOn (fun s : ℝ≥0 => Y s ω / (1 - (s : ℝ)))
      (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
    refine hA₀ω.1.congr_fun ?_ measurableSet_Ioc
    intro s hs
    change X s ω / (1 - (s : ℝ)) = Y s ω / (1 - (s : ℝ))
    rw [hYXω s]
  have hcongr_vProc : (∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖vProc halfPoint s‖ₑ
      ∂pathVariationMeasure (fun t => A t ω)) =
      ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖Vbad s ω‖ₑ
        ∂pathVariationMeasure (fun t => A t ω) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hmem : s ∈ Set.Iic (1 : ℝ≥0) := hs.2
    have hV : Vbad s ω = vProc halfPoint s := by
      simp [Vbad, Set.indicator_of_mem hmem]
    rw [hV]
  have hAint_vProc : (∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖vProc halfPoint s‖ₑ
      ∂pathVariationMeasure (fun t => A t ω)) < ∞ := by
    rw [hcongr_vProc]
    exact hAint_Vbad
  have hEq := lintegral_pathVariationMeasure_eq_of_formula hYω_meas hA_formula hintY
    (φ := fun s : ℝ≥0 => ‖vProc halfPoint s‖ₑ)
    (measurable_enorm.comp (measurable_vProc halfPoint))
  rw [hEq] at hAint_vProc
  exact hAint_vProc

end SemimartingaleExtraction

/-! ### Gaussian concentration estimates for the bridge -/

section GaussianBounds

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma hasLaw_bridgeFuture_zero (hX : IsFiltrationBrownianBridge 𝓕 P X) (s : I) :
    HasLaw (bridgeFuture X 0 s)
      (gaussianReal 0 ⟨(s : ℝ) * (1 - (s : ℝ)),
        mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2)⟩) P := by
  have hβ : IsPreBrownianBridgeReal (bridgeFuture X 0) P :=
    (hX.isBrownianBridgeReal 0 zero_lt_one).toIsPreBrownianBridgeReal
  have hG := hβ.isGaussianProcess.hasGaussianLaw_eval s
  have hmean : ∫ ω, bridgeFuture X 0 s ω ∂P = 0 := hβ.integral_eval s
  have hvar : Var[bridgeFuture X 0 s; P] = (s : ℝ) * (1 - (s : ℝ)) := by
    rw [← covariance_self (hG.aemeasurable), hβ.covariance_eval]
    simp only [min_self]
    ring
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hmean, hvar]
  congr 1
  apply NNReal.coe_injective
  simp only [Real.coe_toNNReal']
  exact max_eq_left (mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2))

omit [IsProbabilityMeasure P] in
private lemma hasLaw_Y_of_mem {Y : ℝ≥0 → Ω → ℝ}
    (hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (hX : IsFiltrationBrownianBridge 𝓕 P X) {s : ℝ≥0}
    (hs : s ∈ Set.Ioo ((1 / 2 : ℝ≥0)) 1) :
    HasLaw (Y s) (gaussianReal 0 ⟨(s : ℝ) * (1 - (s : ℝ)),
      mul_nonneg s.coe_nonneg (sub_nonneg.mpr hs.2.le)⟩) P := by
  let sI : I := ⟨(s : ℝ), s.coe_nonneg, hs.2.le⟩
  have hto : (toUnitInterval s : ℝ) = (sI : ℝ) := by
    rw [toUnitInterval_coe]
    have hle : s ≤ 1 := hs.2.le
    simp [sI, min_eq_left hle]
  have htoeq : toUnitInterval s = sI := Subtype.ext hto
  have hlaw := hasLaw_bridgeFuture_zero hX sI
  refine HasLaw.congr hlaw ?_
  filter_upwards [hYX, hX.zero] with ω hYXω hzero
  rw [hYXω s]
  have hβ := bridgeFuture_zero_toUnitInterval (X := X) s ω
  rw [htoeq] at hβ
  rw [hβ, min_eq_left hs.2.le, hzero, mul_zero, sub_zero]

private lemma gaussianReal_Icc_abs_le {v : ℝ} (hv : 0 < v) {a : ℝ} :
    gaussianReal 0 ⟨v, hv.le⟩ (Set.Icc (-a) a) ≤
      ENNReal.ofReal (2 * a / Real.sqrt (2 * Real.pi * v)) := by
  set vNN : ℝ≥0 := ⟨v, hv.le⟩
  have hvNN : vNN ≠ 0 := by
    intro h
    have h0 : (vNN : ℝ) = 0 := by rw [h]; rfl
    have hv_eq : (vNN : ℝ) = v := rfl
    linarith
  have hvNNpos : (0 : ℝ) < (vNN : ℝ) := by
    change (0 : ℝ) < v
    exact hv
  rw [gaussianReal_apply 0 hvNN]
  have hbound : ∀ x ∈ Set.Icc (-a) a,
      gaussianPDF 0 vNN x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹) := by
    intro x hx
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    have hsqrtpos : 0 < Real.sqrt (2 * Real.pi * (vNN : ℝ)) :=
      Real.sqrt_pos.2 (by positivity)
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (vNN : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hq : 0 ≤ (x - 0) ^ 2 / (2 * (vNN : ℝ)) :=
        div_nonneg (sq_nonneg _) (by positivity)
      rw [neg_div]
      linarith
    have hinv_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹ :=
      inv_nonneg.mpr hsqrtpos.le
    nlinarith [mul_le_mul_of_nonneg_left hexp hinv_nonneg]
  calc
    ∫⁻ x in Set.Icc (-a) a, gaussianPDF 0 vNN x ∂volume
        ≤ ∫⁻ x in Set.Icc (-a) a,
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹) ∂volume :=
          setLIntegral_mono' measurableSet_Icc hbound
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹) *
          volume (Set.Icc (-a) a) := by
          rw [setLIntegral_const]
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (vNN : ℝ)))⁻¹ * (2 * a)) := by
          rw [Real.volume_Icc, show a - (-a) = 2 * a by ring]
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ = ENNReal.ofReal (2 * a / Real.sqrt (2 * Real.pi * v)) := by
          congr 1
          rw [show (vNN : ℝ) = v from rfl, div_eq_mul_inv]
          ring

private lemma gaussianReal_Icc_normalized_le_quarter {s : ℝ}
    (hs0 : (1 / 2 : ℝ) ≤ s) (hs1 : s < 1) :
    gaussianReal 0 ⟨s * (1 - s), mul_nonneg (by linarith) (sub_nonneg.mpr hs1.le)⟩
      (Set.Icc (-(Real.sqrt Real.pi / 8 * Real.sqrt (1 - s)))
              (Real.sqrt Real.pi / 8 * Real.sqrt (1 - s))) ≤ ENNReal.ofReal (1 / 4) := by
  have hu : 0 < 1 - s := by linarith
  have hv : 0 < s * (1 - s) := mul_pos (by linarith) hu
  refine (gaussianReal_Icc_abs_le hv).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hs_nonneg : 0 ≤ s := by linarith
  have hsqrt_u_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.2 hu
  have hsqrt_2πs_pos : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.2 (by positivity)
  have hsqrt_u_ne : Real.sqrt (1 - s) ≠ 0 := hsqrt_u_pos.ne'
  have hsqrt_2πs_ne : Real.sqrt (2 * Real.pi * s) ≠ 0 := hsqrt_2πs_pos.ne'
  have hsplit : Real.sqrt (2 * Real.pi * (s * (1 - s))) =
      Real.sqrt (2 * Real.pi * s) * Real.sqrt (1 - s) := by
    rw [show 2 * Real.pi * (s * (1 - s)) = (2 * Real.pi * s) * (1 - s) by ring]
    exact Real.sqrt_mul (mul_nonneg (by positivity) hs_nonneg) (1 - s)
  rw [hsplit]
  have hratio : (2 * (Real.sqrt Real.pi / 8 * Real.sqrt (1 - s))) /
      (Real.sqrt (2 * Real.pi * s) * Real.sqrt (1 - s)) =
      (1 / 4) * (Real.sqrt Real.pi / Real.sqrt (2 * Real.pi * s)) := by
    field_simp [hsqrt_u_ne]
    ring
  rw [hratio]
  have hdiv_le : Real.sqrt Real.pi / Real.sqrt (2 * Real.pi * s) ≤ 1 := by
    rw [div_le_one hsqrt_2πs_pos, Real.sqrt_le_sqrt_iff (mul_nonneg (by positivity) hs_nonneg)]
    nlinarith [Real.pi_pos, hs0]
  have hsqrt_pi_nonneg : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  nlinarith

end GaussianBounds

/-! ### The probabilistic contradiction -/

section ConditionalContradiction

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

local instance brownianBridgeCounterexampleNullSingletonClassLebesgueNNReal : NullSingletonClass lebesgueNNReal :=
  ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩

private lemma inv_ofReal_sqrt_mul_self {u : ℝ} (hu : 0 < u) :
    (ENNReal.ofReal (Real.sqrt u))⁻¹ * (ENNReal.ofReal (Real.sqrt u))⁻¹ =
      (ENNReal.ofReal u)⁻¹ := by
  have hpos : ENNReal.ofReal (Real.sqrt u) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hu)).ne'
  have htop : ENNReal.ofReal (Real.sqrt u) ≠ ∞ := ENNReal.ofReal_ne_top
  have hmul : ENNReal.ofReal (Real.sqrt u) * ENNReal.ofReal (Real.sqrt u) = ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hu.le]
  rw [← ENNReal.mul_inv (Or.inl hpos) (Or.inl htop), hmul]

private lemma enorm_div_one_sub {x s : ℝ} (hs : 0 < 1 - s) :
    ‖x / (1 - s)‖ₑ = ‖x‖ₑ * (ENNReal.ofReal (1 - s))⁻¹ := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_div, abs_of_pos hs,
    ← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_mul (abs_nonneg x)]
  congr 1

private lemma lintegral_vProc_halfPoint_weighted_Ioo_eq_top :
    (∫⁻ s in Set.Ioo ((1 / 2 : ℝ≥0)) 1,
      ‖vProc halfPoint s‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹ ∂lebesgueNNReal) = ∞ := by
  set φ : ℝ≥0 → ℝ≥0∞ := fun s =>
    ‖vProc halfPoint s‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹
  have hsplit : Set.Ioc ((1 / 2 : ℝ≥0)) 1 = Set.Ioo ((1 / 2 : ℝ≥0)) 1 ∪ {1} := by
    ext s
    simp only [Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases eq_or_lt_of_le h.2 with h1 | h1
      · right; exact h1
      · left; exact ⟨h.1, h1⟩
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨h1, h2.le⟩
      · exact ⟨by norm_num, le_rfl⟩
  have hdisj : Disjoint (Set.Ioo ((1 / 2 : ℝ≥0)) 1) ({1} : Set ℝ≥0) := by
    rw [Set.disjoint_singleton_right]
    intro h
    exact lt_irrefl _ h.2
  have hmeas1 : MeasurableSet ({1} : Set ℝ≥0) := measurableSet_singleton 1
  have hzero1 : (∫⁻ s in ({1} : Set ℝ≥0), φ s ∂lebesgueNNReal) = 0 := by
    rw [Measure.restrict_singleton']
    simp
  have hsum := lintegral_union (μ := lebesgueNNReal) (f := φ) hmeas1 hdisj
  rw [← hsplit, hzero1, add_zero] at hsum
  rw [← hsum]
  change (∫⁻ s in Set.Ioc ((1 / 2 : ℝ≥0)) 1,
    ‖vProc halfPoint s‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹ ∂lebesgueNNReal) = ∞
  exact lintegral_vProc_halfPoint_weighted_eq_top

omit [IsProbabilityMeasure P] in
private lemma measure_Y_le_of_mem {Y : ℝ≥0 → Ω → ℝ}
    (hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (hX : IsFiltrationBrownianBridge 𝓕 P X) {s : ℝ≥0}
    (hs : s ∈ Set.Ioo ((1 / 2 : ℝ≥0)) 1) :
    P {ω | |Y s ω| / Real.sqrt (1 - (s : ℝ)) ≤ Real.sqrt Real.pi / 8} ≤
      ENNReal.ofReal (1 / 4) := by
  have hs0 : (1 / 2 : ℝ) ≤ (s : ℝ) := le_of_lt (by exact_mod_cast hs.1)
  have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs.2
  have hlaw := hasLaw_Y_of_mem hYX hX hs
  have hu : 0 < Real.sqrt (1 - (s : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have hpre : {ω | |Y s ω| / Real.sqrt (1 - (s : ℝ)) ≤ Real.sqrt Real.pi / 8} =
      Y s ⁻¹' Set.Icc (-(Real.sqrt Real.pi / 8 * Real.sqrt (1 - (s : ℝ))))
        (Real.sqrt Real.pi / 8 * Real.sqrt (1 - (s : ℝ))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    constructor
    · intro h
      exact abs_le.mp ((div_le_iff₀ hu).mp h)
    · intro h
      exact (div_le_iff₀ hu).mpr (abs_le.mpr h)
  rw [hpre]
  change P {ω | Y s ω ∈ Set.Icc (-(Real.sqrt Real.pi / 8 * Real.sqrt (1 - (s : ℝ))))
      (Real.sqrt Real.pi / 8 * Real.sqrt (1 - (s : ℝ)))} ≤ ENNReal.ofReal (1 / 4)
  rw [hlaw.measure_eq (p := fun x : ℝ => x ∈ Set.Icc
    (-(Real.sqrt Real.pi / 8 * Real.sqrt (1 - (s : ℝ))))
    (Real.sqrt Real.pi / 8 * Real.sqrt (1 - (s : ℝ)))) measurableSet_Icc]
  exact gaussianReal_Icc_normalized_le_quarter hs0 hs1

private lemma not_ae_lintegral_lt_top (hX : IsFiltrationBrownianBridge 𝓕 P X)
    {Y : ℝ≥0 → Ω → ℝ} (hYjoint : Measurable (Function.uncurry Y))
    (hYX : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (hfin : ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1,
      ‖vProc halfPoint s‖ₑ * ‖Y s ω / (1 - (s : ℝ))‖ₑ ∂lebesgueNNReal < ∞) : False := by
  let φ : ℝ≥0 → ℝ≥0∞ := fun s =>
    ‖vProc halfPoint s‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹
  let ψ : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω =>
    ‖Y s ω‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹
  let Θ : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ s in Set.Ioo ((1 / 2 : ℝ≥0)) 1, φ s * ψ s ω ∂lebesgueNNReal
  let ν : Measure ℝ≥0 := lebesgueNNReal.restrict (Set.Ioo ((1 / 2 : ℝ≥0)) 1)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by
    have hsub : Set.Ioo ((1 / 2 : ℝ≥0)) 1 ⊆ Set.Ioc (0 : ℝ≥0) 1 := by
      intro s hs
      exact ⟨lt_trans (by norm_num) hs.1, hs.2.le⟩
    refine ne_of_lt (lt_of_le_of_lt (measure_mono hsub) ?_)
    rw [lebesgueNNReal_Ioc_unit_eq_one]
    exact ENNReal.one_lt_top)
  have hsqrt_inv_meas : Measurable fun s : ℝ≥0 =>
      (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹ := by
    refine Measurable.inv ?_
    exact Measurable.ennreal_ofReal
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub NNReal.continuous_coe.measurable))
  have hφ_meas : Measurable φ :=
    (measurable_enorm.comp (measurable_vProc halfPoint)).mul hsqrt_inv_meas
  have hψ_joint : Measurable (Function.uncurry ψ) := by
    have h : Function.uncurry ψ = fun p : ℝ≥0 × Ω =>
        ‖Y p.1 p.2‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (p.1 : ℝ))))⁻¹ := by
      funext p; rfl
    rw [h]
    exact (measurable_enorm.comp hYjoint).mul (hsqrt_inv_meas.comp measurable_fst)
  have hψ_meas_s (s : ℝ≥0) : Measurable (ψ s) :=
    hψ_joint.comp (measurable_const.prodMk measurable_id)
  have hφψ_joint : Measurable (Function.uncurry fun s ω => φ s * ψ s ω) :=
    (hφ_meas.comp measurable_fst).mul hψ_joint
  have hΘ_meas : Measurable Θ := by
    change Measurable fun ω => ∫⁻ s, (fun s ω => φ s * ψ s ω) s ω ∂ν
    exact hφψ_joint.lintegral_prod_left
  have hφψ_eq (s : ℝ≥0) (hs : s ∈ Set.Ioo ((1 / 2 : ℝ≥0)) 1) (ω : Ω) :
      φ s * ψ s ω = ‖vProc halfPoint s‖ₑ * ‖Y s ω / (1 - (s : ℝ))‖ₑ := by
    have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs.2
    have hpos : 0 < 1 - (s : ℝ) := by linarith
    have hsqrtpos : 0 < Real.sqrt (1 - (s : ℝ)) := Real.sqrt_pos.2 hpos
    have h2 := enorm_div_one_sub (x := Y s ω) hpos
    simp only [φ, ψ]
    calc
      (‖vProc halfPoint s‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹) *
          (‖Y s ω‖ₑ * (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹)
          = (‖vProc halfPoint s‖ₑ * ‖Y s ω‖ₑ) *
              ((ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹ *
                (ENNReal.ofReal (Real.sqrt (1 - (s : ℝ))))⁻¹) := by ring
      _ = (‖vProc halfPoint s‖ₑ * ‖Y s ω‖ₑ) *
              (ENNReal.ofReal (1 - (s : ℝ)))⁻¹ := by
            rw [inv_ofReal_sqrt_mul_self hpos]
      _ = ‖vProc halfPoint s‖ₑ *
              (‖Y s ω‖ₑ * (ENNReal.ofReal (1 - (s : ℝ)))⁻¹) := by ring
      _ = ‖vProc halfPoint s‖ₑ * ‖Y s ω / (1 - (s : ℝ))‖ₑ := by
            rw [enorm_div_one_sub (x := Y s ω) hpos]
  have hfin_Ioo : ∀ᵐ ω ∂P, Θ ω < ∞ := by
    filter_upwards [hfin] with ω hω
    have heq : Θ ω = ∫⁻ s in Set.Ioo ((1 / 2 : ℝ≥0)) 1,
        ‖vProc halfPoint s‖ₑ * ‖Y s ω / (1 - (s : ℝ))‖ₑ ∂lebesgueNNReal := by
      unfold Θ
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => hφψ_eq s hs ω
    rw [heq]
    have hsub : Set.Ioo ((1 / 2 : ℝ≥0)) 1 ⊆ Set.Ioc (0 : ℝ≥0) 1 := by
      intro s hs
      exact ⟨lt_trans (by norm_num) hs.1, hs.2.le⟩
    exact lt_of_le_of_lt (lintegral_mono_set hsub) hω
  let t : ℕ → Set Ω := fun n => {ω | Θ ω ≤ ENNReal.ofReal (n : ℝ)}
  have ht_meas (n : ℕ) : MeasurableSet (t n) :=
    measurableSet_le hΘ_meas measurable_const
  have ht_mono : Monotone t := by
    intro m n hmn ω hω
    exact hω.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hmn))
  have ht_union : (⋃ n, t n) = {ω | Θ ω < ∞} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn ENNReal.ofReal_lt_top
    · intro hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
      refine ⟨n, ?_⟩
      change Θ ω ≤ ENNReal.ofReal (n : ℝ)
      exact le_of_lt (by simpa using hn)
  have hPunion : P {ω | Θ ω < ∞} = 1 := by
    have hs : MeasurableSet {ω | Θ ω < ∞} := measurableSet_lt hΘ_meas measurable_const
    have hcompl : P {ω | Θ ω < ∞}ᶜ = 0 := hfin_Ioo
    have h := measure_add_measure_compl (μ := P) hs
    rw [hcompl, add_zero, measure_univ] at h
    exact h
  have hlim : Tendsto (fun n => P (t n)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := P) ht_mono
    rwa [ht_union, hPunion] at h
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (3 / 4 : ℝ) ≤ P (t n) :=
    hlim.eventually (Ici_mem_nhds (show (ENNReal.ofReal (3 / 4 : ℝ) : ℝ≥0∞) < 1 by norm_num))
  obtain ⟨K, hK⟩ := hev.exists
  let A : Set Ω := t K
  have hA_meas : MeasurableSet A := ht_meas K
  have hA_prob : ENNReal.ofReal ((3 / 4 : ℝ)) ≤ P A := hK
  have hA_compl : P Aᶜ ≤ ENNReal.ofReal (1 / 4) := by
    have hA_compl_eq : P Aᶜ = 1 - P A := by
      rw [measure_compl hA_meas (measure_ne_top P A), measure_univ]
    rw [hA_compl_eq]
    have h34 : (1 : ℝ≥0∞) - ENNReal.ofReal (3 / 4 : ℝ) = ENNReal.ofReal (1 / 4) := by
      have hsum : ENNReal.ofReal (3 / 4 : ℝ) + ENNReal.ofReal (1 / 4 : ℝ) = 1 := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      rw [← hsum, ENNReal.add_sub_cancel_left (by norm_num)]
    rw [← h34]
    exact tsub_le_tsub_left hA_prob 1
  have hYsec (s : ℝ≥0) : Measurable (Y s) :=
    hYjoint.comp (measurable_const.prodMk measurable_id)
  have hinner_lower (s : ℝ≥0) (hs : s ∈ Set.Ioo ((1 / 2 : ℝ≥0)) 1) :
      ENNReal.ofReal (Real.sqrt Real.pi / 8 / 2) ≤ ∫⁻ ω in A, ψ s ω ∂P := by
    let B : Set Ω := {ω | Real.sqrt Real.pi / 8 ≤ |Y s ω| / Real.sqrt (1 - (s : ℝ))}
    have hB_meas : MeasurableSet B := by
      refine measurableSet_le measurable_const ?_
      exact (_root_.continuous_abs.measurable.comp (hYsec s)).div_const _
    have hB_compl : P Bᶜ ≤ ENNReal.ofReal (1 / 4) := by
      refine le_trans (measure_mono ?_) (measure_Y_le_of_mem hYX hX hs)
      intro ω hω
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact le_of_lt hω
    have hAB_prob : ENNReal.ofReal (1 / 2) ≤ P (A ∩ B) := by
      have hAB_compl : P (A ∩ B)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
        rw [Set.compl_inter]
        calc
          P (Aᶜ ∪ Bᶜ) ≤ P Aᶜ + P Bᶜ := measure_union_le _ _
          _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hA_compl hB_compl
          _ = ENNReal.ofReal (1 / 2) := by
                rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
                norm_num
      have hAB_meas : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
      have hcomp_eq : P (A ∩ B) = 1 - P (A ∩ B)ᶜ := by
        have hsum : P (A ∩ B) + P (A ∩ B)ᶜ = 1 := by
          rw [measure_add_measure_compl hAB_meas, measure_univ]
        have hne : P (A ∩ B)ᶜ ≠ ∞ := measure_ne_top P _
        rw [← hsum, ENNReal.add_sub_cancel_right hne]
      rw [hcomp_eq]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 1 - ENNReal.ofReal (1 / 2 : ℝ) := by
        have hsum : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
        rw [← hsum, ENNReal.add_sub_cancel_left (by norm_num)]
      rw [hhalf]
      exact tsub_le_tsub_left hAB_compl 1
    have hψ_eq : ∀ ω, ψ s ω = ENNReal.ofReal (|Y s ω| / Real.sqrt (1 - (s : ℝ))) := by
      intro ω
      have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs.2
      have hpos : 0 < 1 - (s : ℝ) := by linarith
      have hsqrtpos : 0 < Real.sqrt (1 - (s : ℝ)) := Real.sqrt_pos.2 hpos
      simp only [ψ]
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_inv_of_pos hsqrtpos,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
    have hlow : ∀ ω ∈ A ∩ B, ENNReal.ofReal (Real.sqrt Real.pi / 8) ≤ ψ s ω := by
      intro ω hω
      rw [hψ_eq ω]
      exact ENNReal.ofReal_le_ofReal hω.2
    calc
      ENNReal.ofReal (Real.sqrt Real.pi / 8 / 2)
          = ENNReal.ofReal (Real.sqrt Real.pi / 8) * ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
      _ ≤ ENNReal.ofReal (Real.sqrt Real.pi / 8) * P (A ∩ B) := by gcongr
      _ = ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.sqrt Real.pi / 8) ∂P := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in A ∩ B, ψ s ω ∂P :=
            setLIntegral_mono' (hA_meas.inter hB_meas) fun ω hω => hlow ω hω
      _ ≤ ∫⁻ ω in A, ψ s ω ∂P := lintegral_mono_set (Set.inter_subset_left)
  have hswap : ∫⁻ ω in A, Θ ω ∂P =
      ∫⁻ s in Set.Ioo ((1 / 2 : ℝ≥0)) 1, φ s * (∫⁻ ω in A, ψ s ω ∂P) ∂lebesgueNNReal := by
    rw [← lintegral_indicator hA_meas]
    have hfun : ∀ ω, A.indicator Θ ω =
        ∫⁻ s, A.indicator (fun _ => (1 : ℝ≥0∞)) ω * (φ s * ψ s ω) ∂ν := by
      intro ω
      by_cases hω : ω ∈ A
      · simp only [Set.indicator_of_mem hω, one_mul]
        change (∫⁻ s in Set.Ioo ((1 / 2 : ℝ≥0)) 1, φ s * ψ s ω ∂lebesgueNNReal) =
          ∫⁻ s, φ s * ψ s ω ∂ν
        rfl
      · simp only [Set.indicator_of_notMem hω, zero_mul]
        simp
    simp_rw [hfun]
    have hjoint : AEMeasurable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) =>
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω * (φ s * ψ s ω)) (P.prod ν) := by
      have h1 : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) =>
          A.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
        (measurable_const.indicator hA_meas).comp measurable_fst
      have h2 : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) =>
          φ s * ψ s ω) := by
        have hswap_fun : (Function.uncurry fun (ω : Ω) (s : ℝ≥0) => φ s * ψ s ω) =
            (Function.uncurry fun (s : ℝ≥0) (ω : Ω) => φ s * ψ s ω) ∘ Prod.swap := by
          funext p
          rfl
        rw [hswap_fun]
        exact hφψ_joint.comp measurable_swap
      exact (h1.mul h2).aemeasurable
    rw [lintegral_lintegral_swap hjoint]
    refine lintegral_congr fun s => ?_
    have hinner : (fun ω : Ω =>
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω * (φ s * ψ s ω)) =
        fun ω => φ s * (A.indicator (fun _ => (1 : ℝ≥0∞)) ω * ψ s ω) := by
      funext ω
      ring
    rw [hinner]
    have hmeas_inner : Measurable fun ω : Ω =>
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω * ψ s ω :=
      (measurable_const.indicator hA_meas).mul (hψ_meas_s s)
    rw [lintegral_const_mul _ hmeas_inner]
    congr 1
    rw [← lintegral_indicator hA_meas]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω]
  have hAint_top : ∫⁻ ω in A, Θ ω ∂P = ∞ := by
    rw [hswap]
    have hlower : (∫⁻ s in Set.Ioo ((1 / 2 : ℝ≥0)) 1,
        φ s * ENNReal.ofReal (Real.sqrt Real.pi / 8 / 2) ∂lebesgueNNReal) = ∞ := by
      rw [lintegral_mul_const _ hφ_meas]
      rw [lintegral_vProc_halfPoint_weighted_Ioo_eq_top]
      rw [mul_comm]
      refine ENNReal.mul_top ?_
      rw [ENNReal.ofReal_ne_zero_iff]
      positivity
    rw [← top_le_iff, ← hlower]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    gcongr
    exact hinner_lower s hs
  have hAint_fin : ∫⁻ ω in A, Θ ω ∂P ≤ ENNReal.ofReal (K : ℝ) := by
    calc
      ∫⁻ ω in A, Θ ω ∂P ≤ ∫⁻ ω in A, ENNReal.ofReal (K : ℝ) ∂P :=
        setLIntegral_mono' hA_meas fun ω hω => hω
      _ = ENNReal.ofReal (K : ℝ) * P A := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (K : ℝ) * 1 := by
            gcongr
            calc P A ≤ P Set.univ := measure_mono (Set.subset_univ A)
              _ = 1 := measure_univ
      _ = ENNReal.ofReal (K : ℝ) := by rw [mul_one]
  rw [hAint_top] at hAint_fin
  exact (not_le_of_gt ENNReal.ofReal_lt_top) hAint_fin

end ConditionalContradiction

/-! ### The target theorem -/

section Target

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The ordinary integrals in Theorem 19.9 (ii) and Lemma 19.10 (i) need not exist. For every
`𝓕`-Brownian bridge `X` there are functions `v t`, `t ∈ [0, 1]`, that are not random and satisfy the
assumptions of 19.9 (ii), hence each those of 19.10 (i), but such that some `v t` is not integrable
with respect to `X` on `[0, 1]`, even in the extended sense of Chapter 18. -/
theorem exists_not_isExtendedSemimartingaleIntegrand_of_isFiltrationBrownianBridge
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    ∃ v : I → ℝ≥0 → ℝ, (∀ t, Measurable (v t)) ∧
      (∀ t, ∫⁻ r in Set.Ioc 0 1, ‖v t r‖ₑ ^ 2 ∂lebesgueNNReal < ∞) ∧
      (∀ t : I, ∫ r in Set.Ioc 0 1, v t r ∂lebesgueNNReal = t) ∧
        (∀ s t : I, ∫ r in Set.Ioc 0 1, v s r * v t r ∂lebesgueNNReal = min (s : ℝ) t) ∧
          ∃ t, ¬ IsExtendedSemimartingaleIntegrand 𝓕 P X fun r _ ↦ (Set.Iic 1).indicator (v t) r := by
  refine ⟨vProc, measurable_vProc, lintegral_vProc_sq_lt_top, integral_vProc_Ioc,
    integral_vProc_mul_Ioc, halfPoint, ?_⟩
  intro hExt
  obtain ⟨Y, -, hYjoint, hYX, hYfin⟩ :=
    ae_lintegral_vProc_mul_lt_top_of_isExtended (𝓕 := 𝓕) (P := P) h𝓕 hX hExt
  exact not_ae_lintegral_lt_top (𝓕 := 𝓕) (P := P) hX hYjoint hYX hYfin

end Target
