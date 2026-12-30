/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.Internal.BrownianCalculus.BrownianLinear
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.StochasticCalculus.DefinitionChecks
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Brownian.GaussianProcesses
public import Kallenberg.Brownian.PathProperties
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess

/-! # Auxiliary results: transience of Brownian motion in dimension at least three

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.StochasticCalculus
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section Deterministic

/-- Sum of squares after updating one coordinate. -/
private lemma sum_sq_update {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (h : ℝ) :
    ∑ k : Fin d, (Function.update x i h k) ^ 2 = (∑ k : Fin d, (x k) ^ 2) - (x i) ^ 2 + h ^ 2 := by
  classical
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
    (fun k => (Function.update x i h k) ^ 2) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
    (fun k => (x k) ^ 2) (Finset.mem_univ i)
  have herase : ∑ k ∈ (Finset.univ : Finset (Fin d)).erase i,
      (Function.update x i h k) ^ 2 = ∑ k ∈ (Finset.univ : Finset (Fin d)).erase i, (x k) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [Function.update_self] at h1
  linarith

/-- The function `x ↦ 1 + |x|²` on `Fin 3 → ℝ`. -/
private def radialSq (x : Fin 3 → ℝ) : ℝ := 1 + ∑ i : Fin 3, (x i) ^ 2

/-- The radial function `x ↦ (1 + |x|²)^(-1/2)` on `Fin 3 → ℝ`. -/
private noncomputable def radialKernel (x : Fin 3 → ℝ) : ℝ := radialSq x ^ (-(1 : ℝ) / 2)

private lemma radialSq_pos (x : Fin 3 → ℝ) : 0 < radialSq x := by
  have h : 0 ≤ ∑ i : Fin 3, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold radialSq
  linarith

private lemma radialSq_one_le (x : Fin 3 → ℝ) : 1 ≤ radialSq x := by
  have h : 0 ≤ ∑ i : Fin 3, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold radialSq
  linarith

private lemma radialKernel_pos (x : Fin 3 → ℝ) : 0 < radialKernel x :=
  Real.rpow_pos_of_pos (radialSq_pos x) _

private lemma radialKernel_le_one (x : Fin 3 → ℝ) : radialKernel x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (radialSq_one_le x) (by norm_num)

private lemma radialSq_update (x : Fin 3 → ℝ) (i : Fin 3) (h : ℝ) :
    radialSq (Function.update x i h) = radialSq x + h ^ 2 - (x i) ^ 2 := by
  unfold radialSq
  rw [sum_sq_update]
  ring

private lemma radialSq_contDiff : ContDiff ℝ 2 radialSq := by
  unfold radialSq
  refine contDiff_const.add ?_
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).pow 2

private lemma radialKernel_contDiff : ContDiff ℝ 2 radialKernel := by
  unfold radialKernel
  exact radialSq_contDiff.rpow_const_of_ne fun x => ne_of_gt (radialSq_pos x)

private lemma radialGrad_contDiff (i : Fin 3) :
    ContDiff ℝ 2 (fun y : Fin 3 → ℝ => - y i * radialSq y ^ (-(3 : ℝ) / 2)) := by
  have hcoord : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => y i) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
  have hpow : ContDiff ℝ 2 (fun y : Fin 3 → ℝ => radialSq y ^ (-(3 : ℝ) / 2)) :=
    radialSq_contDiff.rpow_const_of_ne fun y => ne_of_gt (radialSq_pos y)
  exact hcoord.neg.mul hpow

private lemma hasDerivAt_radialKernel_update (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun h => radialKernel (Function.update x i h))
      (- x i * radialSq x ^ (-(3 : ℝ) / 2)) (x i) := by
  let R : ℝ → ℝ := fun h => radialSq x + h ^ 2 - (x i) ^ 2
  have hval : (fun h => radialKernel (Function.update x i h)) = fun h => R h ^ (-(1 : ℝ) / 2) := by
    funext h
    simp only [radialKernel, R, radialSq_update]
  rw [hval]
  have hRderiv : HasDerivAt R (2 * x i) (x i) := by
    have h1 : HasDerivAt (fun h : ℝ => h ^ 2) (2 * x i) (x i) := by
      simpa using (hasDerivAt_pow 2 (x i))
    have h2 := (h1.const_add (radialSq x)).sub_const ((x i) ^ 2)
    simpa [R] using h2
  have hRx : R (x i) = radialSq x := by
    simp [R]
  have hpow := Real.hasDerivAt_rpow_const (x := R (x i)) (p := -(1 : ℝ) / 2) (Or.inl (by
    rw [hRx]
    exact ne_of_gt (radialSq_pos x)))
  have hcomp := hpow.comp (x i) hRderiv
  have hcomp' : HasDerivAt (fun h => R h ^ (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * (R (x i)) ^ (-(1 : ℝ) / 2 - 1) * (2 * x i)) (x i) := by
    simpa only [Function.comp_def] using hcomp
  refine hcomp'.congr_deriv ?_
  rw [hRx]
  have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
  rw [hexp]
  ring

private lemma partialDeriv_radialKernel (i : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i radialKernel x = - x i * radialSq x ^ (-(3 : ℝ) / 2) := by
  have hdiff : DifferentiableAt ℝ radialKernel x :=
    (radialKernel_contDiff.differentiable (by norm_num)) x
  rw [(partialDeriv_spec (f := radialKernel)).1 x i hdiff]
  exact (hasDerivAt_radialKernel_update x i).deriv

private lemma hasDerivAt_partialDeriv_radialKernel_update (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun h => partialDeriv i radialKernel (Function.update x i h))
      (- radialSq x ^ (-(3 : ℝ) / 2) + 3 * (x i) ^ 2 * radialSq x ^ (-(5 : ℝ) / 2)) (x i) := by
  let R : ℝ → ℝ := fun h => radialSq x + h ^ 2 - (x i) ^ 2
  have hval : (fun h => partialDeriv i radialKernel (Function.update x i h)) =
      fun h => - h * R h ^ (-(3 : ℝ) / 2) := by
    funext h
    rw [partialDeriv_radialKernel]
    simp only [R, radialSq_update, Function.update_self]
  rw [hval]
  have hRderiv : HasDerivAt R (2 * x i) (x i) := by
    have h1 : HasDerivAt (fun h : ℝ => h ^ 2) (2 * x i) (x i) := by
      simpa using (hasDerivAt_pow 2 (x i))
    have h2 := (h1.const_add (radialSq x)).sub_const ((x i) ^ 2)
    simpa [R] using h2
  have hRx : R (x i) = radialSq x := by simp [R]
  have hlin : HasDerivAt (fun h : ℝ => - h) (-1) (x i) := hasDerivAt_neg' (x i)
  have hpow := Real.hasDerivAt_rpow_const (x := R (x i)) (p := -(3 : ℝ) / 2) (Or.inl (by
    rw [hRx]
    exact ne_of_gt (radialSq_pos x)))
  have hcomp := hpow.comp (x i) hRderiv
  have hmul := hlin.mul hcomp
  have hmul' : HasDerivAt (fun h : ℝ => - h * R h ^ (-(3 : ℝ) / 2))
      (-1 * (R (x i)) ^ (-(3 : ℝ) / 2) + -x i * (-(3 : ℝ) / 2 * (R (x i)) ^ (-(3 : ℝ) / 2 - 1) * (2 * x i)))
      (x i) := by
    convert hmul using 1
    · funext h
      simp [Pi.mul_apply]
    · rfl
  refine hmul'.congr_deriv ?_
  rw [hRx]
  have hexp : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
  rw [hexp]
  ring

private lemma partialDeriv_radialKernel_differentiableAt (i : Fin 3) (x : Fin 3 → ℝ) :
    DifferentiableAt ℝ (partialDeriv i radialKernel) x := by
  have hfun : partialDeriv i radialKernel = fun y : Fin 3 → ℝ => - y i * radialSq y ^ (-(3 : ℝ) / 2) :=
    funext (partialDeriv_radialKernel i)
  rw [hfun]
  exact ((radialGrad_contDiff i).differentiable (by norm_num)) x

private lemma partialDeriv_radialKernel_self (i : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (partialDeriv i radialKernel) x =
      - radialSq x ^ (-(3 : ℝ) / 2) + 3 * (x i) ^ 2 * radialSq x ^ (-(5 : ℝ) / 2) := by
  rw [(partialDeriv_spec (f := partialDeriv i radialKernel)).1 x i
    (partialDeriv_radialKernel_differentiableAt i x)]
  exact (hasDerivAt_partialDeriv_radialKernel_update x i).deriv

private lemma radialSq_rpow_neg_three_halves (x : Fin 3 → ℝ) :
    radialSq x ^ (-(3 : ℝ) / 2) = radialSq x * radialSq x ^ (-(5 : ℝ) / 2) := by
  have hr : 0 < radialSq x := radialSq_pos x
  rw [show -(3 : ℝ) / 2 = 1 + (-(5 : ℝ) / 2) by norm_num, Real.rpow_add hr, Real.rpow_one]

private lemma sum_partialDeriv_radialKernel_self (x : Fin 3 → ℝ) :
    ∑ i : Fin 3, partialDeriv i (partialDeriv i radialKernel) x =
      -3 * radialSq x ^ (-(5 : ℝ) / 2) := by
  simp_rw [partialDeriv_radialKernel_self]
  rw [Finset.sum_add_distrib]
  have hconst : ∑ i : Fin 3, - radialSq x ^ (-(3 : ℝ) / 2) =
      -3 * radialSq x ^ (-(3 : ℝ) / 2) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hquad : ∑ i : Fin 3, 3 * (x i) ^ 2 * radialSq x ^ (-(5 : ℝ) / 2) =
      3 * (∑ i : Fin 3, (x i) ^ 2) * radialSq x ^ (-(5 : ℝ) / 2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hconst, hquad, radialSq_rpow_neg_three_halves x]
  unfold radialSq
  ring

private lemma continuous_radialKernel : Continuous radialKernel :=
  radialKernel_contDiff.continuous

private lemma continuous_partialDeriv_radialKernel (i : Fin 3) :
    Continuous (partialDeriv i radialKernel) := by
  have hfun : partialDeriv i radialKernel =
      fun y : Fin 3 → ℝ => - y i * radialSq y ^ (-(3 : ℝ) / 2) :=
    funext (partialDeriv_radialKernel i)
  rw [hfun]
  exact (radialGrad_contDiff i).continuous

private lemma continuous_partialDeriv_self_radialKernel (i : Fin 3) :
    Continuous (fun y : Fin 3 → ℝ => partialDeriv i (partialDeriv i radialKernel) y) := by
  have hfun : (fun y : Fin 3 → ℝ => partialDeriv i (partialDeriv i radialKernel) y) =
      fun y : Fin 3 → ℝ =>
        - radialSq y ^ (-(3 : ℝ) / 2) + 3 * (y i) ^ 2 * radialSq y ^ (-(5 : ℝ) / 2) :=
    funext (partialDeriv_radialKernel_self i)
  rw [hfun]
  have hSq : Continuous radialSq := radialSq_contDiff.continuous
  have h3 : Continuous fun y : Fin 3 → ℝ => radialSq y ^ (-(3 : ℝ) / 2) :=
    hSq.rpow_const fun y => Or.inl (ne_of_gt (radialSq_pos y))
  have h5 : Continuous fun y : Fin 3 → ℝ => radialSq y ^ (-(5 : ℝ) / 2) :=
    hSq.rpow_const fun y => Or.inl (ne_of_gt (radialSq_pos y))
  exact h3.neg.add ((continuous_const.mul ((continuous_apply i).pow 2)).mul h5)

private lemma radialSq_rpow_five_halves_pos (x : Fin 3 → ℝ) :
    0 < radialSq x ^ (-(5 : ℝ) / 2) :=
  Real.rpow_pos_of_pos (radialSq_pos x) _

private lemma radialSq_rpow_five_halves_le_one (x : Fin 3 → ℝ) :
    radialSq x ^ (-(5 : ℝ) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (radialSq_one_le x) (by norm_num)

private lemma gaussianReal_Icc_toReal_le {K : ℝ} (hK : 0 ≤ K) {t : ℝ≥0} (ht : t ≠ 0) :
    (gaussianReal 0 t (Set.Icc (-K) K)).toReal ≤
      2 * K / Real.sqrt (2 * Real.pi * (t : ℝ)) := by
  have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  have hdenpos : 0 < Real.sqrt (2 * Real.pi * (t : ℝ)) := by positivity
  have hint_nonneg : 0 ≤ ∫ x in Set.Icc (-K) K, gaussianPDFReal 0 t x :=
    setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg 0 t x
  rw [gaussianReal_apply_eq_integral 0 ht, ENNReal.toReal_ofReal hint_nonneg]
  have hpdf : ∀ x ∈ Set.Icc (-K) K,
      gaussianPDFReal 0 t x ≤ (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ := by
    intro x _
    unfold gaussianPDFReal
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (t : ℝ))) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (x - 0))) (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hdenpos.le)
  have hIntpdf : IntegrableOn (gaussianPDFReal 0 t) (Set.Icc (-K) K) volume :=
    (integrable_gaussianPDFReal 0 t).integrableOn
  have hIntconst : IntegrableOn (fun _ : ℝ => (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹)
      (Set.Icc (-K) K) volume :=
    integrable_const _
  have hvol : volume.real (Set.Icc (-K) K) = 2 * K := by
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  calc ∫ x in Set.Icc (-K) K, gaussianPDFReal 0 t x
      ≤ ∫ x in Set.Icc (-K) K, (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ :=
        setIntegral_mono_on hIntpdf hIntconst measurableSet_Icc hpdf
    _ = volume.real (Set.Icc (-K) K) * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ := by
        rw [setIntegral_const, smul_eq_mul]
    _ = (2 * K) * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ := by rw [hvol]
    _ = 2 * K / Real.sqrt (2 * Real.pi * (t : ℝ)) := by ring

private lemma tendsto_gaussianReal_Icc_toReal_zero {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun t : ℝ≥0 => (gaussianReal 0 t (Set.Icc (-K) K)).toReal) atTop (𝓝 0) := by
  have hcoetop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlin : Tendsto (fun t : ℝ≥0 => 2 * Real.pi * (t : ℝ)) atTop atTop := by
    have h := Filter.Tendsto.pos_mul_atTop (show 0 < 2 * Real.pi by positivity)
      (tendsto_const_nhds (x := 2 * Real.pi)) hcoetop
    exact h
  have hsqrt : Tendsto (fun t : ℝ≥0 => Real.sqrt (2 * Real.pi * (t : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  have hdiv : Tendsto (fun t : ℝ≥0 => 2 * K / Real.sqrt (2 * Real.pi * (t : ℝ))) atTop (𝓝 0) :=
    hsqrt.const_div_atTop (2 * K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
  · filter_upwards with t
    exact ENNReal.toReal_nonneg
  · filter_upwards [eventually_ne_atTop (0 : ℝ≥0)] with t ht
    exact gaussianReal_Icc_toReal_le hK ht

private lemma one_add_sq_rpow_neg_half_le_inv {N : ℝ} (hN : 0 < N) :
    (1 + N ^ 2) ^ (-(1 : ℝ) / 2) ≤ N⁻¹ := by
  have hle : N ^ 2 ≤ 1 + N ^ 2 := by linarith [sq_nonneg N]
  have h1 : (1 + N ^ 2) ^ (-(1 : ℝ) / 2) ≤ (N ^ 2) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
  have h2 : (N ^ 2) ^ (-(1 : ℝ) / 2) = N⁻¹ := by
    have h2base : (N ^ 2 : ℝ) = N ^ (2 : ℝ) := (Real.rpow_natCast N 2).symm
    calc
      (N ^ 2 : ℝ) ^ (-(1 : ℝ) / 2) = (N ^ (2 : ℝ)) ^ (-(1 : ℝ) / 2) := by rw [h2base]
      _ = N ^ ((2 : ℝ) * (-(1 : ℝ) / 2)) := (Real.rpow_mul hN.le 2 (-(1 : ℝ) / 2)).symm
      _ = N ^ (-1 : ℝ) := by norm_num
      _ = N⁻¹ := Real.rpow_neg_one N
  exact h1.trans_eq h2

private lemma exists_radial_bound_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ (1 + K ^ 2) ^ (-(1 : ℝ) / 2) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hnpos : (0 : ℝ) < (n : ℝ) :=
    lt_trans (one_div_pos.mpr hε) hn
  have hmul : 1 < (n : ℝ) * ε := by
    have h := (div_lt_iff₀ hε).mp hn
    linarith [mul_comm (n : ℝ) ε]
  have h1n : (n : ℝ)⁻¹ < ε := by
    rw [show (n : ℝ)⁻¹ = 1 / (n : ℝ) by ring]
    exact (div_lt_iff₀ hnpos).mpr (by linarith [mul_comm (n : ℝ) ε])
  refine ⟨(n : ℝ), hnpos.le, ?_⟩
  exact (one_add_sq_rpow_neg_half_le_inv hnpos).trans_lt h1n

end Deterministic

section BrownianTools

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

end BrownianTools

section RadialTools

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A sum of three continuous local martingales is a continuous local martingale. -/
private lemma isContinuousLocalMartingale_fin3_sum (h𝓕 : 𝓕.IsCompleteFor P)
    (J : Fin 3 → ℝ≥0 → Ω → ℝ) (hJ : ∀ i, IsContinuousLocalMartingale 𝓕 P (J i)) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ J 0 t ω + J 1 t ω + J 2 t ω) := by
  have h01 := IsContinuousLocalMartingale.add h𝓕 (hJ 0) (hJ 1)
  have h012 := IsContinuousLocalMartingale.add h𝓕 h01 (hJ 2)
  simpa [add_assoc] using h012

end RadialTools

local instance transienceProbabilityMeasureCompletion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure (NullMeasurableSpace α μ) NullMeasurableSpace.instMeasurableSpace μ.completion :=
  ⟨by change μ Set.univ = 1; exact measure_univ⟩

section Transience

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 19.6 (ii) (Lévy, Kakutani): for a Brownian motion `B` in `ℝ^d`,
`d ≥ 3`, `|B_t| → ∞` almost surely. -/
theorem ae_tendsto_norm_brownian_atTop {d : ℕ} (hd : 3 ≤ d) {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖B t ω‖) atTop atTop := by
  classical
  let Ωc : Type _ := NullMeasurableSpace Ω P
  obtain ⟨𝓖, h𝓖ind, h𝓖complete, h𝓖rc, hBG⟩ :=
    exists_completeInduced_of_isBrownianVec (P := P) hB
  let X : ℝ≥0 → Ωc → Fin 3 → ℝ := fun t ω i => B t ω (Fin.castLE hd i)
  let Y : ℝ≥0 → Ωc → ℝ := fun t ω => radialKernel (X t ω)
  let Hfun : (Fin 3 → ℝ) → ℝ := fun x => radialSq x ^ (-(5 : ℝ) / 2)

  have hcoord_zero : ∀ᵐ ω ∂P.completion, X 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i : Fin 3 =>
      (hBG.isBrownianVec.isBrownianReal (Fin.castLE hd i)).eval_zero_ae_eq_zero] with ω hω
    funext i
    exact hω i

  have hXreal (i : Fin 3) : IsBrownianReal (fun t ω => X t ω i) P.completion :=
    hBG.isBrownianVec.isBrownianReal (Fin.castLE hd i)

  have hXfil (i : Fin 3) : HasIndepFutureIncrements (fun t ω => X t ω i) 𝓖 P.completion := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (Fin.castLE hd i)
    have h := hasIndepFutureIncrements_brownian_linear (P := P.completion) (𝓕 := 𝓖)
      hBG.hasIndepFutureIncrements L
    refine { adapted := fun t => ?_, indep := fun s => ?_ }
    · simpa [X, L, PiLp.proj_apply] using h.adapted t
    · simpa [X, L, PiLp.proj_apply] using h.indep s

  have hXcont : ∀ᵐ ω ∂P.completion, Continuous fun t => X t ω := by
    filter_upwards [ae_all_iff.2 fun i : Fin 3 => (hXreal i).cont] with ω hω
    exact continuous_pi fun i => hω i

  have hclm (i : Fin 3) : IsContinuousLocalMartingale 𝓖 P.completion (fun t ω => X t ω i) :=
    (isCovariation_brownian (hXreal i) (hXfil i)).1
  have hcov_self (i : Fin 3) :
      IsCovariation 𝓖 P.completion (fun t ω => X t ω i) (fun t ω => X t ω i) (fun t _ => (t : ℝ)) :=
    (isCovariation_brownian (hXreal i) (hXfil i)).2

  have hcov_ne (i j : Fin 3) (hij : i ≠ j) :
      IsCovariation 𝓖 P.completion (fun t ω => X t ω i) (fun t ω => X t ω j) (fun _ _ => 0) := by
    let s : ℝ := Real.sqrt 2
    have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
    have hij' : Fin.castLE hd i ≠ Fin.castLE hd j := fun h => hij (Fin.castLE_injective hd h)
    let Cplus : ℝ≥0 → Ωc → ℝ := fun t ω => (X t ω i + X t ω j) / s
    let Cminus : ℝ≥0 → Ωc → ℝ := fun t ω => (X t ω i - X t ω j) / s
    have hplusR : IsFiltrationBrownianReal 𝓖 P.completion Cplus := by
      have h := isFiltrationBrownianReal_pair_linear hBG (Fin.castLE hd i) (Fin.castLE hd j)
        hij' 1 (by norm_num)
      simpa [Cplus, X, s] using h
    have hminusR : IsFiltrationBrownianReal 𝓖 P.completion Cminus := by
      have h := isFiltrationBrownianReal_pair_linear hBG (Fin.castLE hd i) (Fin.castLE hd j)
        hij' (-1) (by norm_num)
      simpa [Cminus, X, s, sub_eq_add_neg] using h
    have hCp := isCovariation_brownian hplusR.isBrownianReal hplusR.hasIndepFutureIncrements
    have hCm := isCovariation_brownian hminusR.isBrownianReal hminusR.hasIndepFutureIncrements
    have hSscaled := isCovariation_const_mul hCp.2 s s
    have hS : IsCovariation 𝓖 P.completion (fun t ω => X t ω i + X t ω j)
        (fun t ω => X t ω i + X t ω j) (fun t _ => 2 * (t : ℝ)) := by
      refine IsCovariation.congr h𝓖complete hSscaled ?_ ?_ ?_
      · filter_upwards with ω t
        simp only [Cplus]
        field_simp [hs_ne]
      · filter_upwards with ω t
        simp only [Cplus]
        field_simp [hs_ne]
      · filter_upwards with ω t
        simp [hs2]
    have hDscaled := isCovariation_const_mul hCm.2 s s
    have hD : IsCovariation 𝓖 P.completion (fun t ω => X t ω i - X t ω j)
        (fun t ω => X t ω i - X t ω j) (fun t _ => 2 * (t : ℝ)) := by
      refine IsCovariation.congr h𝓖complete hDscaled ?_ ?_ ?_
      · filter_upwards with ω t
        simp only [Cminus]
        field_simp [hs_ne]
      · filter_upwards with ω t
        simp only [Cminus]
        field_simp [hs_ne]
      · filter_upwards with ω t
        simp [hs2]
    have hp := isCovariation_polarization h𝓖complete (hclm i) (hclm j) hS hD
    refine IsCovariation.congr h𝓖complete hp (Indistinguishable.refl P.completion _)
      (Indistinguishable.refl P.completion _) ?_
    filter_upwards with ω t
    simp

  have hdec (i : Fin 3) : IsContinuousSemimartingaleDecomposition 𝓖 P.completion
      (fun t ω => X t ω i) (fun t ω => X t ω i) (fun _ _ => (0 : ℝ)) :=
    { adapted := (hXfil i).adapted
      isContinuousLocalMartingale := hclm i
      adapted_variation := adapted_const 𝓖 (0 : ℝ)
      continuous_variation := .of_forall fun _ => continuous_const
      zero_variation := .of_forall fun _ => rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ => by simp }

  let Cmat : Fin 3 → Fin 3 → ℝ≥0 → Ωc → ℝ := fun i j t ω => if i = j then (t : ℝ) else 0
  have hC (i j : Fin 3) : IsSemimartingaleCovariation 𝓖 P.completion
      (fun t ω => X t ω i) (fun t ω => X t ω j) (Cmat i j) := by
    by_cases h : i = j
    · subst j
      simp only [Cmat, ite_true]
      exact ⟨fun t ω => X t ω i, fun _ _ => (0 : ℝ), fun t ω => X t ω i, fun _ _ => (0 : ℝ),
        hdec i, hdec i, hcov_self i⟩
    · simp only [Cmat, h, ↓reduceIte]
      exact ⟨fun t ω => X t ω i, fun _ _ => (0 : ℝ), fun t ω => X t ω j, fun _ _ => (0 : ℝ),
        hdec i, hdec j, hcov_ne i j h⟩

  let V : Fin 3 → ℝ≥0 → Ωc → ℝ := fun i t ω => partialDeriv i radialKernel (X t ω)
  have hVstrong (i : Fin 3) : StronglyAdapted 𝓖 (V i) := by
    intro t
    have hXmeasure : Measurable[𝓖 t] (fun ω : Ωc => X t ω) := by
      refine (@measurable_pi_iff Ωc (Fin 3) (fun _ => ℝ) (𝓖 t) _ (fun ω => X t ω)).mpr ?_
      intro j
      exact (hXfil j).adapted t
    exact ((continuous_partialDeriv_radialKernel i).measurable.comp hXmeasure).stronglyMeasurable
  have hVcont_ae (i : Fin 3) : ∀ᵐ ω ∂P.completion, Continuous fun t => V i t ω := by
    filter_upwards [hXcont] with ω hω
    exact (continuous_partialDeriv_radialKernel i).comp hω

  have hWexists (i : Fin 3) :
      ∃ W : ℝ≥0 → Ωc → ℝ, StronglyAdapted 𝓖 W ∧ (∀ ω, Continuous fun t => W t ω) ∧
        Indistinguishable P.completion (V i) W :=
    exists_continuous_indistinguishable h𝓖complete (hVstrong i) (hVcont_ae i)
  choose W hWstrong hWcont hWV using hWexists
  have hWprog (i : Fin 3) : IsStronglyProgressive 𝓖 (W i) :=
    (hWstrong i).isStronglyProgressive_of_continuous (hWcont i)
  have hWbounded (i : Fin 3) :
      ∀ᵐ ω ∂P.completion, ∀ t, ∃ C : ℝ, ∀ s ≤ t, |W i s ω| ≤ C :=
    .of_forall fun ω t => exists_abs_le_of_continuous (hWcont i ω) t
  have hMVW (i : Fin 3) :
      IsMartingaleIntegrand 𝓖 P.completion (fun t ω => X t ω i) (W i) :=
    isMartingaleIntegrand_of_bounded h𝓖complete (hclm i) (hWprog i) (hWbounded i)

  have hJexists (i : Fin 3) :
      ∃ J : ℝ≥0 → Ωc → ℝ,
        IsStochasticIntegral 𝓖 P.completion (fun t ω => X t ω i) (W i) J ∧
          ∀ ω, (Continuous fun t => J t ω) ∧ J 0 ω = 0 :=
    exists_isStochasticIntegral h𝓖complete (hclm i) (hMVW i)
  choose J hJstoch hJreg using hJexists

  have hIsemi (i : Fin 3) : IsSemimartingaleIntegral 𝓖 P.completion
      (fun t ω => X t ω i) (fun t ω => partialDeriv i radialKernel (X t ω)) (J i) := by
    have hIW : IsSemimartingaleIntegral 𝓖 P.completion (fun t ω => X t ω i) (W i) (J i) :=
      ((isSemimartingaleIntegral_special_cases h𝓖complete).1
        (fun t ω => X t ω i) (hclm i) (hMVW i)).mpr (hJstoch i)
    refine IsSemimartingaleIntegral.congr_ae h𝓖complete (hdec i) hIW ?_
    filter_upwards [hWV i] with ω hω
    exact ae_of_all _ fun s => (hω s).symm

  let L : ℝ≥0 → Ωc → ℝ := fun t ω => J 0 t ω + J 1 t ω + J 2 t ω
  have hLloc : IsLocalMartingale 𝓖 P.completion L :=
    (isContinuousLocalMartingale_fin3_sum h𝓖complete J
      (fun i => (hJstoch i).isContinuousLocalMartingale)).toIsLocalMartingale
  have hLcont (ω : Ωc) : Continuous fun t => L t ω := by
    exact ((hJreg 0 ω).1.add (hJreg 1 ω).1).add (hJreg 2 ω).1
  have hLzero (ω : Ωc) : L 0 ω = 0 := by
    simp [L, (hJreg 0 ω).2, (hJreg 1 ω).2, (hJreg 2 ω).2]
  have hLsum (t : ℝ≥0) (ω : Ωc) : L t ω = ∑ i : Fin 3, J i t ω := by
    rw [Fin.sum_univ_three]

  have hXsm : IsVectorContinuousSemimartingale 𝓖 P.completion X :=
    fun i => isContinuousSemimartingale_examples.1 (fun t ω => X t ω i) (hclm i)
  have hIto := ito_formula h𝓖complete hXsm radialKernel_contDiff hIsemi hC

  let D : Fin 3 → ℝ≥0 → Ωc → ℝ := fun i t ω =>
    partialDeriv i (partialDeriv i radialKernel) (X t ω)
  let A : ℝ≥0 → Ωc → ℝ := fun t ω => (-(1 / 2)) * ∑ i : Fin 3,
    finiteVariationIntegral (D i) (fun s _ => (s : ℝ)) t ω

  have hdiag_integrable (ω : Ωc) (hcontω : Continuous fun t => X t ω) (i : Fin 3) (t : ℝ≥0) :
      IntegrableOn (fun s : ℝ≥0 => D i s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    have hcont : Continuous fun s : ℝ≥0 => D i s ω :=
      (continuous_partialDeriv_self_radialKernel i).comp hcontω
    obtain ⟨C, hCb⟩ := exists_abs_le_of_continuous hcont t
    have hsfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_lt_top
    refine IntegrableOn.of_bound hsfin hcont.aestronglyMeasurable.restrict C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hCb s hs.2

  have hdiag_sum_integral (ω : Ωc) (hcontω : Continuous fun t => X t ω) (t : ℝ≥0) :
      (∑ i : Fin 3, finiteVariationIntegral (D i) (fun s _ => (s : ℝ)) t ω) =
        ∫ s in Set.Ioc 0 t, -3 * Hfun (X s ω) ∂lebesgueNNReal := by
    simp_rw [finiteVariationIntegral_time_eq_integral]
    rw [← integral_finsetSum Finset.univ (fun i _ => hdiag_integrable ω hcontω i t)]
    apply integral_congr_ae
    exact Eventually.of_forall fun s => by
      change (∑ i : Fin 3, partialDeriv i (partialDeriv i radialKernel) (X s ω)) =
        -3 * Hfun (X s ω)
      rw [sum_partialDeriv_radialKernel_self]

  have hdouble_eq (ω : Ωc) (hcontω : Continuous fun t => X t ω) (t : ℝ≥0) :
      (∑ i : Fin 3, ∑ j : Fin 3,
        finiteVariationIntegral
          (fun s ω => partialDeriv i (partialDeriv j radialKernel) (X s ω)) (Cmat i j) t ω) =
        ∑ i : Fin 3, finiteVariationIntegral (D i) (fun s _ => (s : ℝ)) t ω := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Cmat, D]
    · intro j _ hji
      have hij : i ≠ j := fun h => hji h.symm
      have hzero : Cmat i j = fun _ _ => (0 : ℝ) := by
        funext t ω
        simp [Cmat, hij]
      rw [hzero]
      exact finiteVariationIntegral_zero_right _ _ _
    · intro hi
      exact absurd (Finset.mem_univ i) hi

  have hYeq : Indistinguishable P.completion Y (fun t ω => 1 + L t ω - A t ω) := by
    filter_upwards [hIto, hcoord_zero, hXcont] with ω hItoω h0 hcontω
    intro t
    have h := hItoω t
    change radialKernel (X t ω) = radialKernel (X 0 ω) + ∑ i, J i t ω +
      1 / 2 * (∑ i, ∑ j, finiteVariationIntegral
        (fun s ω => partialDeriv i (partialDeriv j radialKernel) (X s ω)) (Cmat i j) t ω) at h
    rw [h0, hdouble_eq ω hcontω t, ← hLsum t ω] at h
    dsimp only [Y]
    rw [h]
    simp only [radialKernel, radialSq]
    dsimp only [A]
    norm_num

  have hV_eval (i : Fin 3) (t : ℝ≥0) (ω : Ωc) :
      V i t ω = partialDeriv i radialKernel (X t ω) := rfl

  have hA_formula (ω : Ωc) (hcontω : Continuous fun t => X t ω) (t : ℝ≥0) :
      A t ω = (3 / 2) * ∫ s in Set.Ioc 0 t, Hfun (X s ω) ∂lebesgueNNReal := by
    have hint : IntegrableOn (fun s : ℝ≥0 => Hfun (X s ω)) (Set.Ioc 0 t) lebesgueNNReal := by
      have hcont : Continuous fun s : ℝ≥0 => Hfun (X s ω) := by
        have hH : Continuous Hfun := by
          have hSq : Continuous radialSq := radialSq_contDiff.continuous
          exact hSq.rpow_const fun x => Or.inl (ne_of_gt (radialSq_pos x))
        exact hH.comp hcontω
      have hsfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        exact ENNReal.coe_lt_top
      refine IntegrableOn.of_bound hsfin hcont.aestronglyMeasurable.restrict 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs, abs_of_nonneg (radialSq_rpow_five_halves_pos _).le]
      exact radialSq_rpow_five_halves_le_one _
    have hsum := hdiag_sum_integral ω hcontω t
    dsimp only [A]
    rw [hsum, integral_const_mul]
    ring

  have hA_nonneg (ω : Ωc) (hcontω : Continuous fun t => X t ω) (t : ℝ≥0) : 0 ≤ A t ω := by
    rw [hA_formula ω hcontω t]
    exact mul_nonneg (by norm_num) (integral_nonneg fun s => (radialSq_rpow_five_halves_pos _).le)

  have hH_integrable (ω : Ωc) (hcontω : Continuous fun t => X t ω) (t : ℝ≥0) :
      IntegrableOn (fun s : ℝ≥0 => Hfun (X s ω)) (Set.Ioc 0 t) lebesgueNNReal := by
    have hH : Continuous Hfun := by
      have hSq : Continuous radialSq := radialSq_contDiff.continuous
      exact hSq.rpow_const fun x => Or.inl (ne_of_gt (radialSq_pos x))
    have hcont : Continuous fun s : ℝ≥0 => Hfun (X s ω) := hH.comp hcontω
    have hsfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_lt_top
    refine IntegrableOn.of_bound hsfin hcont.aestronglyMeasurable.restrict 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    rw [Real.norm_eq_abs, abs_of_nonneg (radialSq_rpow_five_halves_pos _).le]
    exact radialSq_rpow_five_halves_le_one _

  have hA_le (ω : Ωc) (hcontω : Continuous fun t => X t ω) (t : ℝ≥0) :
      A t ω ≤ (3 / 2) * (t : ℝ) := by
    rw [hA_formula ω hcontω t]
    have hint := hH_integrable ω hcontω t
    have hint1 : IntegrableOn (fun _ : ℝ≥0 => (1 : ℝ)) (Set.Ioc 0 t) lebesgueNNReal := by
      have hsfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        exact ENNReal.coe_lt_top
      exact IntegrableOn.of_bound hsfin aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ => by simp)
    have hle : ∫ s in Set.Ioc 0 t, Hfun (X s ω) ∂lebesgueNNReal ≤
        ∫ _s in Set.Ioc 0 t, (1 : ℝ) ∂lebesgueNNReal := by
      exact setIntegral_mono_on hint hint1 measurableSet_Ioc fun s _ => radialSq_rpow_five_halves_le_one _
    have hval : (∫ _s in Set.Ioc 0 t, (1 : ℝ) ∂lebesgueNNReal) = (t : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    rw [hval] at hle
    nlinarith

  have hA_mono (ω : Ωc) (hcontω : Continuous fun t => X t ω) {s t : ℝ≥0} (hst : s ≤ t) :
      A s ω ≤ A t ω := by
    rw [hA_formula ω hcontω s, hA_formula ω hcontω t]
    have hInt : IntegrableOn (fun u : ℝ≥0 => Hfun (X u ω)) (Set.Ioc 0 t) lebesgueNNReal :=
      hH_integrable ω hcontω t
    have hnonneg : 0 ≤ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 t)] fun u : ℝ≥0 => Hfun (X u ω) :=
      Eventually.of_forall fun _ => (radialSq_rpow_five_halves_pos _).le
    have hle : ∫ u in Set.Ioc 0 s, Hfun (X u ω) ∂lebesgueNNReal ≤
        ∫ u in Set.Ioc 0 t, Hfun (X u ω) ∂lebesgueNNReal :=
      setIntegral_mono_set hInt hnonneg (Set.Ioc_subset_Ioc_right hst).eventuallySubset
    exact mul_le_mul_of_nonneg_left hle (by norm_num)

  have hA_mono_ae : ∀ᵐ ω ∂P.completion, Monotone fun t => A t ω := by
    filter_upwards [hXcont] with ω hω
    exact fun s t hst => hA_mono ω hω hst

  have hAid_adapted : Adapted 𝓖 (fun t (_ : Ωc) => (t : ℝ)) := fun _ => measurable_const
  have hAid_cont : ∀ᵐ ω ∂P.completion, Continuous fun t : ℝ≥0 => (t : ℝ) :=
    .of_forall fun _ => NNReal.continuous_coe
  have hAid_var : HasLocallyFiniteVariation P.completion (fun t (_ : Ωc) => (t : ℝ)) :=
    .of_forall fun _ => Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone
      (fun a b hab => NNReal.coe_le_coe.mpr hab)

  let Q : ℝ≥0 → Ωc → ℝ := fun t ω => Hfun (X t ω)
  have hQcontfun : Continuous Hfun := by
    have hSq : Continuous radialSq := radialSq_contDiff.continuous
    exact hSq.rpow_const fun x => Or.inl (ne_of_gt (radialSq_pos x))
  have hQstrong : StronglyAdapted 𝓖 Q := by
    intro t
    have hXmeasure : Measurable[𝓖 t] (fun ω : Ωc => X t ω) := by
      refine (@measurable_pi_iff Ωc (Fin 3) (fun _ => ℝ) (𝓖 t) _ (fun ω => X t ω)).mpr ?_
      intro j
      exact (hXfil j).adapted t
    exact (hQcontfun.measurable.comp hXmeasure).stronglyMeasurable
  have hQcont_ae : ∀ᵐ ω ∂P.completion, Continuous fun t => Q t ω := by
    filter_upwards [hXcont] with ω hω
    exact hQcontfun.comp hω
  obtain ⟨Z, hZstrong, hZcont, hQZ⟩ :=
    exists_continuous_indistinguishable h𝓖complete hQstrong hQcont_ae
  have hZprog : IsStronglyProgressive 𝓖 Z :=
    hZstrong.isStronglyProgressive_of_continuous hZcont
  have hZvar : IsVariationIntegrand 𝓖 P.completion (fun t (_ : Ωc) => (t : ℝ)) Z :=
    isVariationIntegrand_of_continuous hAid_cont hAid_var hZprog
      (.of_forall fun ω => hZcont ω)
  have hZFVIadapted : Adapted 𝓖 (finiteVariationIntegral Z (fun s (_ : Ωc) => (s : ℝ))) :=
    (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓖complete
      hAid_adapted hAid_cont hAid_var hZvar).1
  let AZ : ℝ≥0 → Ωc → ℝ := fun t ω =>
    (3 / 2) * finiteVariationIntegral Z (fun s _ => (s : ℝ)) t ω
  have hAZadapted : Adapted 𝓖 AZ := fun t => measurable_const.mul (hZFVIadapted t)

  have hAind : Indistinguishable P.completion A AZ := by
    filter_upwards [hQZ, hXcont] with ω hωQ hωX
    intro t
    rw [hA_formula ω hωX t]
    dsimp only [AZ]
    rw [finiteVariationIntegral_time_eq_integral]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun s => hωQ s

  have hAadapted : Adapted 𝓖 A :=
    (stronglyAdapted_of_indistinguishable h𝓖complete hAZadapted.stronglyAdapted hAind.symm).adapted

  have hAint (t : ℝ≥0) : Integrable (A t) P.completion := by
    refine Integrable.of_bound ((hAadapted.stronglyAdapted t).mono (𝓖.le t)).aestronglyMeasurable
      (3 * (t : ℝ) / 2) ?_
    filter_upwards [hXcont] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hA_nonneg ω hω t)]
    linarith [hA_le ω hω t]

  have hAsub : Submartingale A 𝓖 P.completion := by
    refine ⟨hAadapted.stronglyAdapted, fun s t hst => ?_, hAint⟩
    have hmono : A s ≤ᵐ[P.completion] A t := by
      filter_upwards [hA_mono_ae] with ω hω
      exact hω hst
    have hcond := condExp_mono (μ := P.completion) (m := 𝓖 s) (hAint s) (hAint t) hmono
    have hself : condExp (𝓖 s) P.completion (A s) =ᵐ[P.completion] A s :=
      EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (𝓖.le s) (hAadapted.stronglyAdapted s) (hAint s))
    exact (hself.symm.le).trans hcond

  have hYstrong : StronglyAdapted 𝓖 Y := by
    intro t
    have hXmeasure : Measurable[𝓖 t] (fun ω : Ωc => X t ω) := by
      refine (@measurable_pi_iff Ωc (Fin 3) (fun _ => ℝ) (𝓖 t) _ (fun ω => X t ω)).mpr ?_
      intro j
      exact (hXfil j).adapted t
    exact (continuous_radialKernel.measurable.comp hXmeasure).stronglyMeasurable

  have hYint (t : ℝ≥0) : Integrable (Y t) P.completion := by
    refine Integrable.of_bound ((hYstrong t).mono (𝓖.le t)).aestronglyMeasurable (1 : ℝ) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (radialKernel_pos (X t ω)).le]
    exact radialKernel_le_one (X t ω)

  have hL_bound_le (ω : Ωc) (hYω : ∀ t, Y t ω = 1 + L t ω - A t ω)
      (hcontω : Continuous fun t => X t ω) {u T : ℝ≥0} (hu : u ≤ T) :
      |L u ω| ≤ 1 + 3 * (T : ℝ) / 2 := by
    have hA0 : 0 ≤ A u ω := hA_nonneg ω hcontω u
    have hAT : A u ω ≤ (3 / 2) * (u : ℝ) := hA_le ω hcontω u
    have hY0 : 0 ≤ Y u ω := (radialKernel_pos (X u ω)).le
    have hY1 : Y u ω ≤ 1 := radialKernel_le_one (X u ω)
    have hLu : L u ω = Y u ω - 1 + A u ω := by linarith [hYω u]
    have hucoe : (u : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hu
    rw [hLu, abs_le]
    constructor <;> linarith

  have hL_stopped_bound (T : ℝ≥0) :
      ∀ᵐ ω ∂P.completion,
        ∀ t, |stoppedProcess L (fun _ : Ωc => (T : WithTop ℝ≥0)) t ω| ≤ 1 + 3 * (T : ℝ) / 2 := by
    filter_upwards [hYeq, hXcont] with ω hYω hcontω
    intro t
    rw [stoppedProcess_const_apply]
    exact hL_bound_le ω hYω hcontω (min_le_right t T)

  have hL_stopped_mart (T : ℝ≥0) :
      Martingale (stoppedProcess L (fun _ : Ωc => (T : WithTop ℝ≥0))) 𝓖 P.completion := by
    have hloc : IsLocalMartingale 𝓖 P.completion
        (stoppedProcess L (fun _ : Ωc => (T : WithTop ℝ≥0))) :=
      isLocalMartingale_stoppedProcess h𝓖complete hLloc
        (ae_of_all _ fun ω => (hLcont ω).isRightContinuous) (isStoppingTime_const 𝓖 T)
    exact martingale_of_isLocalMartingale_of_bounded hloc (hL_stopped_bound T)

  have hLmart : Martingale L 𝓖 P.completion := by
    refine ⟨hLloc.stronglyAdapted, fun s t hst => ?_⟩
    let τ : Ωc → WithTop ℝ≥0 := fun _ => (t : WithTop ℝ≥0)
    have hM := hL_stopped_mart t
    have hcond := hM.condExp_ae_eq hst
    have hLt : L t =ᵐ[P.completion] (stoppedProcess L τ) t := by
      filter_upwards with ω
      change L t ω = stoppedProcess L (fun _ : Ωc => (t : WithTop ℝ≥0)) t ω
      rw [stoppedProcess_const_apply, min_self]
    have hLs : (stoppedProcess L τ) s =ᵐ[P.completion] L s := by
      filter_upwards with ω
      change stoppedProcess L (fun _ : Ωc => (t : WithTop ℝ≥0)) s ω = L s ω
      rw [stoppedProcess_const_apply, min_eq_left hst]
    exact (condExp_congr_ae hLt).trans (hcond.trans hLs)

  have hYsuper : Supermartingale Y 𝓖 P.completion := by
    have h1super : Supermartingale (fun _ : ℝ≥0 => fun _ : Ωc => (1 : ℝ)) 𝓖 P.completion :=
      (martingale_const 𝓖 P.completion (1 : ℝ)).supermartingale
    have h1L : Supermartingale (fun t ω => 1 + L t ω) 𝓖 P.completion :=
      Supermartingale.add_martingale h1super hLmart
    have hYprime : Supermartingale (fun t ω => 1 + L t ω - A t ω) 𝓖 P.completion :=
      Supermartingale.sub_submartingale h1L hAsub
    exact hYprime.congr hYstrong fun t => (hYeq.ae_eq_eval t).symm

  have hnegY_sub : Submartingale (fun t ω => - Y t ω) 𝓖 P.completion := hYsuper.neg
  have hnegY_rc : ∀ᵐ ω ∂P.completion, IsRightContinuous fun t => - Y t ω := by
    filter_upwards [hXcont] with ω hω
    exact ((continuous_radialKernel.comp hω).neg).isRightContinuous
  have hnegY_Lp (t : ℝ≥0) :
      eLpNorm (fun ω => - Y t ω) (1 : ℝ≥0∞) P.completion ≤ (1 : ℝ≥0) := by
    have hmeas : AEStronglyMeasurable (fun ω => -Y t ω) P.completion :=
      ((hYstrong t).mono (𝓖.le t)).aestronglyMeasurable.neg
    have hbound : ∀ᵐ ω ∂P.completion, ‖-Y t ω‖ ≤ (1 : ℝ) := by
      filter_upwards with ω
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (radialKernel_pos (X t ω)).le]
      exact radialKernel_le_one (X t ω)
    have h := eLpNorm_le_of_ae_bound (p := (1 : ℝ≥0∞)) (μ := P.completion) hmeas hbound
    simpa using h

  have hnegY_conv : ∀ᵐ ω ∂P.completion,
      ∃ l : ℝ, Tendsto (fun t => - Y t ω) atTop (𝓝 l) :=
    Kallenberg.Internal.Martingale.submartingale_ae_exists_tendsto_atTop hnegY_sub hnegY_rc (C := 1) hnegY_Lp
  have hYconv : ∀ᵐ ω ∂P.completion,
      ∃ G : ℝ, Tendsto (fun t => Y t ω) atTop (𝓝 G) := by
    filter_upwards [hnegY_conv] with ω hω
    obtain ⟨l, hl⟩ := hω
    exact ⟨-l, by simpa using hl.neg⟩

  let seq : ℕ → Ωc → ℝ := fun n ω => Y (n : ℝ≥0) ω

  have hseq_small_law (K : ℝ) (hK : 0 ≤ K) :
      Tendsto (fun n : ℕ => P.completion.real {ω | |X (n : ℝ≥0) ω 0| ≤ K}) atTop (𝓝 0) := by
    have hlaw_t := tendsto_gaussianReal_Icc_toReal_zero (K := K) hK
    have hnat : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    have hcomp : Tendsto (fun n : ℕ => (gaussianReal 0 (n : ℝ≥0) (Set.Icc (-K) K)).toReal)
        atTop (𝓝 0) := hlaw_t.comp hnat
    have hfun : ∀ n : ℕ, P.completion.real {ω | |X (n : ℝ≥0) ω 0| ≤ K} =
        (gaussianReal 0 (n : ℝ≥0) (Set.Icc (-K) K)).toReal := by
      intro n
      have hLaw := (hXreal 0).hasLaw_eval (n : ℝ≥0)
      have hset : MeasurableSet {x : ℝ | |x| ≤ K} := by measurability
      have hseteq : {x : ℝ | |x| ≤ K} = Set.Icc (-K) K := by
        ext x
        simp [abs_le]
      calc
        P.completion.real {ω | |X (n : ℝ≥0) ω 0| ≤ K}
            = (gaussianReal 0 (n : ℝ≥0)).real {x : ℝ | |x| ≤ K} :=
              hLaw.measureReal_eq (p := fun x : ℝ => |x| ≤ K) hset
        _ = (gaussianReal 0 (n : ℝ≥0) (Set.Icc (-K) K)).toReal := by
              rw [Measure.real_def, hseteq]
    exact hcomp.congr (fun n => (hfun n).symm)

  have hseq_integral_nonneg (n : ℕ) : 0 ≤ ∫ ω, seq n ω ∂P.completion :=
    integral_nonneg fun ω => (radialKernel_pos (X (n : ℝ≥0) ω)).le

  have hseq_integral_le (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
      ∫ ω, seq n ω ∂P.completion ≤
        P.completion.real {ω | |X (n : ℝ≥0) ω 0| ≤ K} + (1 + K ^ 2) ^ (-(1 : ℝ) / 2) := by
    let S : Set Ωc := {ω | |X (n : ℝ≥0) ω 0| ≤ K}
    let c : ℝ := (1 + K ^ 2) ^ (-(1 : ℝ) / 2)
    have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hc_nonneg : 0 ≤ c := hcpos.le
    have hSmeas : MeasurableSet S := by
      have hmeasZ : Measurable fun ω : Ωc => X (n : ℝ≥0) ω 0 :=
        ((hXfil (0 : Fin 3)).adapted (n : ℝ≥0)).mono (𝓖.le _) le_rfl
      exact measurableSet_le (continuous_abs.measurable.comp hmeasZ) measurable_const
    have hScomp : MeasurableSet Sᶜ := hSmeas.compl
    let bnd : Ωc → ℝ := S.indicator (fun _ => (1 : ℝ)) + Sᶜ.indicator (fun _ => c)
    have h1int : Integrable (S.indicator (fun _ : Ωc => (1 : ℝ))) P.completion := by
      refine Integrable.of_bound (stronglyMeasurable_const.indicator hSmeas).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      by_cases hω : ω ∈ S <;> simp [Set.indicator, hω]
    have h2int : Integrable (Sᶜ.indicator (fun _ : Ωc => c)) P.completion := by
      refine Integrable.of_bound (stronglyMeasurable_const.indicator hScomp).aestronglyMeasurable c ?_
      filter_upwards with ω
      by_cases hω : ω ∈ Sᶜ
      · simp [Set.indicator, hω, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
      · simp [Set.indicator, hω, hc_nonneg]
    have hbnd_int : Integrable bnd P.completion := h1int.add h2int
    have hpoint : ∀ ω, seq n ω ≤ bnd ω := by
      intro ω
      by_cases hω : ω ∈ S
      · have hbndω : bnd ω = 1 := by
          simp [bnd, Set.indicator, hω]
        rw [hbndω]
        exact radialKernel_le_one (X (n : ℝ≥0) ω)
      · have hnot : ω ∈ Sᶜ := hω
        have hbndω : bnd ω = c := by
          simp [bnd, Set.indicator, hω, hnot]
        rw [hbndω]
        have hxlt : K < |X (n : ℝ≥0) ω 0| := lt_of_not_ge hω
        have hsum0 : (X (n : ℝ≥0) ω 0) ^ 2 ≤ ∑ i : Fin 3, (X (n : ℝ≥0) ω i) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 3 => (X (n : ℝ≥0) ω i) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
        have hKsq : K ^ 2 ≤ (X (n : ℝ≥0) ω 0) ^ 2 := by
          have hKabs : |K| ≤ |X (n : ℝ≥0) ω 0| := by
            rw [abs_of_nonneg hK]
            exact le_of_lt hxlt
          have h1 := (sq_le_sq (a := K) (b := X (n : ℝ≥0) ω 0)).mpr hKabs
          simpa [sq_abs] using h1
        have hbase : 1 + K ^ 2 ≤ radialSq (X (n : ℝ≥0) ω) := by
          unfold radialSq
          linarith
        have hrpow := Real.rpow_le_rpow_of_nonpos (x := 1 + K ^ 2) (y := radialSq (X (n : ℝ≥0) ω))
          (z := -(1 : ℝ) / 2) (show 0 < 1 + K ^ 2 by positivity) hbase (by norm_num)
        simpa [seq, Y, radialKernel, c] using hrpow
    have hInt_le : ∫ ω, seq n ω ∂P.completion ≤ ∫ ω, bnd ω ∂P.completion :=
      integral_mono (hYint (n : ℝ≥0)) hbnd_int hpoint
    have hbnd_eq : ∫ ω, bnd ω ∂P.completion =
        P.completion.real S + c * P.completion.real Sᶜ := by
      dsimp [bnd]
      rw [integral_add h1int h2int, integral_indicator hSmeas, integral_indicator hScomp]
      rw [setIntegral_const, setIntegral_const]
      simp [smul_eq_mul]
      ring
    calc
      ∫ ω, seq n ω ∂P.completion ≤ ∫ ω, bnd ω ∂P.completion := hInt_le
      _ = P.completion.real S + c * P.completion.real Sᶜ := hbnd_eq
      _ ≤ P.completion.real S + c := by
        have hreal : P.completion.real Sᶜ ≤ 1 := measureReal_le_one
        have hmul : c * P.completion.real Sᶜ ≤ c := by
          calc
            c * P.completion.real Sᶜ ≤ c * 1 := mul_le_mul_of_nonneg_left hreal hc_nonneg
            _ = c := mul_one c
        linarith

  have hseq_integral_tendsto : Tendsto (fun n : ℕ => ∫ ω, seq n ω ∂P.completion) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK, hKlt⟩ := exists_radial_bound_lt (half_pos hε)
    have hsmall := hseq_small_law K hK
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsmall (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have hle := hseq_integral_le K hK n
    have hsmall_lt : P.completion.real {ω | |X (n : ℝ≥0) ω 0| ≤ K} < ε / 2 := by
      have hd := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (measureReal_nonneg (μ := P.completion) (s := _))] at hd
      exact hd
    have hnonneg := hseq_integral_nonneg n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith

  let Gseq : Ωc → ℝ := fun ω => limUnder atTop (fun n : ℕ => seq n ω)
  have hseq_strong (n : ℕ) : StronglyMeasurable (seq n) := by
    change StronglyMeasurable (Y (n : ℝ≥0))
    exact (hYstrong (n : ℝ≥0)).mono (𝓖.le (n : ℝ≥0))
  have hGseq_meas : StronglyMeasurable Gseq := by
    exact StronglyMeasurable.limUnder (l := atTop) (f := fun n : ℕ => seq n) hseq_strong
  have hseq_lim : ∀ᵐ ω ∂P.completion, Tendsto (fun n : ℕ => seq n ω) atTop (𝓝 (Gseq ω)) := by
    filter_upwards [hYconv] with ω hω
    obtain ⟨G, hG⟩ := hω
    have hnat : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    have hcomp : Tendsto (fun n : ℕ => seq n ω) atTop (𝓝 G) := hG.comp hnat
    simpa [Gseq, hcomp.limUnder_eq] using hcomp
  have hGseq_nonneg : 0 ≤ᵐ[P.completion] Gseq := by
    filter_upwards [hseq_lim] with ω hω
    exact ge_of_tendsto hω (Eventually.of_forall fun n => (radialKernel_pos (X (n : ℝ≥0) ω)).le)
  have hGseq_le_one : Gseq ≤ᵐ[P.completion] fun _ => (1 : ℝ) := by
    filter_upwards [hseq_lim] with ω hω
    exact le_of_tendsto hω (Eventually.of_forall fun n => radialKernel_le_one (X (n : ℝ≥0) ω))
  have hGseq_int : Integrable Gseq P.completion := by
    refine Integrable.of_bound hGseq_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hGseq_nonneg, hGseq_le_one] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hdom := tendsto_integral_of_dominated_convergence (μ := P.completion)
    (F := fun n : ℕ => seq n) (f := Gseq) (bound := fun _ => (1 : ℝ))
    (fun n => (hseq_strong n).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun n => by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (radialKernel_pos (X (n : ℝ≥0) ω)).le]
      exact radialKernel_le_one (X (n : ℝ≥0) ω))
    hseq_lim
  have hintG_zero : ∫ ω, Gseq ω ∂P.completion = 0 :=
    tendsto_nhds_unique hdom hseq_integral_tendsto
  have hGseq_zero : Gseq =ᵐ[P.completion] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hGseq_nonneg hGseq_int).mp hintG_zero
  have hseq_zero : ∀ᵐ ω ∂P.completion, Tendsto (fun n : ℕ => seq n ω) atTop (𝓝 0) := by
    filter_upwards [hseq_lim, hGseq_zero] with ω hlim hzero
    have hlim' := hlim
    rw [show Gseq ω = 0 from hzero] at hlim'
    exact hlim'

  have hY_tendsto_zero : ∀ᵐ ω ∂P.completion, Tendsto (fun t : ℝ≥0 => Y t ω) atTop (𝓝 0) := by
    filter_upwards [hYconv, hseq_zero] with ω hconv hseq
    obtain ⟨G, hG⟩ := hconv
    have hnat : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    have hGseq : Tendsto (fun n : ℕ => seq n ω) atTop (𝓝 G) := hG.comp hnat
    have hG0 : G = 0 := tendsto_nhds_unique hGseq hseq
    simpa [hG0] using hG

  filter_upwards [hY_tendsto_zero] with ω hYlim
  rw [tendsto_atTop]
  intro y
  by_cases hy : y ≤ 0
  · filter_upwards with t
    linarith [norm_nonneg (B t ω)]
  · have hypos : 0 < y := lt_of_not_ge hy
    let K : ℝ := y + 1
    have hKpos : 0 < K := by dsimp [K]; linarith
    let c : ℝ := (1 + K ^ 2) ^ (-(1 : ℝ) / 2)
    have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hev : ∀ᶠ t in atTop, radialKernel (X t ω) < c :=
      hYlim.eventually (Iio_mem_nhds hcpos)
    filter_upwards [hev] with t ht
    let x : Fin 3 → ℝ := X t ω
    have hA0_gt : K ^ 2 < ∑ i : Fin 3, (x i) ^ 2 := by
      by_contra hle
      push Not at hle
      have hbase : 1 + (∑ i : Fin 3, (x i) ^ 2) ≤ 1 + K ^ 2 := by linarith
      have hc_le : (1 + K ^ 2) ^ (-(1 : ℝ) / 2) ≤
          (1 + (∑ i : Fin 3, (x i) ^ 2)) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
      have hc_le' : c ≤ radialKernel x := by
        simpa [c, radialKernel, radialSq, x] using hc_le
      have ht' : radialKernel x < c := ht
      linarith
    have hsum_le : (∑ i : Fin 3, (x i) ^ 2) ≤ ∑ k : Fin d, (B t ω k) ^ 2 := by
      let emb : Fin 3 → Fin d := Fin.castLE hd
      have hinj : Function.Injective emb := Fin.castLE_injective hd
      have hx_eq : ∑ i : Fin 3, (x i) ^ 2 = ∑ i : Fin 3, (B t ω (emb i)) ^ 2 := rfl
      rw [hx_eq]
      have himage : (∑ k ∈ Finset.univ.image emb, (B t ω k) ^ 2) =
          ∑ i : Fin 3, (B t ω (emb i)) ^ 2 := by
        refine Finset.sum_image ?_
        intro a _ b _ hab
        exact hinj hab
      rw [← himage]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro k _ _
      exact sq_nonneg _
    have hnorm_sq : ‖B t ω‖ ^ 2 = ∑ k : Fin d, (B t ω k) ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (B t ω)
    have hKsq_lt_norm : K ^ 2 < ‖B t ω‖ ^ 2 := by
      rw [hnorm_sq]
      exact hA0_gt.trans_le hsum_le
    have hy_le_K : y ≤ K := by dsimp [K]; linarith
    have hysq : y ^ 2 < K ^ 2 := by nlinarith [hypos, hy_le_K]
    have hy_sq_lt_norm : y ^ 2 < ‖B t ω‖ ^ 2 := hysq.trans hKsq_lt_norm
    have hy_lt_norm : y < ‖B t ω‖ := (sq_lt_sq₀ hypos.le (norm_nonneg _)).mp hy_sq_lt_norm
    exact le_of_lt hy_lt_norm

end Transience

end Kallenberg.Internal.BrownianCalculus
