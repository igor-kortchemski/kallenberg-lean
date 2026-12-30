/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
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

/-! # Brownian-bridge kernels and Riemann bounds

Good versions, bridge kernels, their integrability, and the Riemann-sum estimates used to decompose
a Brownian bridge. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Paths of the bridge and a continuous adapted version -/

section GoodVersion

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

/-- The map `t ↦ min t 1` as a point of the unit interval. -/
noncomputable def nnrealToUnitInterval (t : ℝ≥0) : I :=
  ⟨((min t 1 : ℝ≥0) : ℝ), ((min t 1 : ℝ≥0)).coe_nonneg,
    NNReal.coe_le_coe.mpr (min_le_right t 1)⟩
/-- Under the stated hypotheses, proves `Continuous nnrealToUnitInterval`. -/
lemma continuous_toI : Continuous nnrealToUnitInterval := by
  refine Continuous.subtype_mk (f := fun t : ℝ≥0 ↦ ((min t 1 : ℝ≥0) : ℝ)) ?_ ?_
  fun_prop
private lemma toI_coe (t : ℝ≥0) : (nnrealToUnitInterval t : ℝ) = ((min t 1 : ℝ≥0) : ℝ) := rfl
private lemma unitInterval_toNNReal_toI (t : ℝ≥0) :
    unitInterval.toNNReal (nnrealToUnitInterval t) = min t 1 := by
  apply NNReal.coe_injective
  rw [unitInterval.coe_toNNReal, toI_coe]
/-- Under the stated hypotheses, proves `(nnrealToUnitInterval t : ℝ) = t`. -/
lemma toI_eq_self {t : ℝ≥0} (ht : t ≤ 1) : (nnrealToUnitInterval t : ℝ) = t := by
  rw [toI_coe, min_eq_left ht]

/-- The formula of `bridgeFuture X 0` at `nnrealToUnitInterval t`. -/
lemma bridgeFuture_zero_toI (t : ℝ≥0) (ω : Ω) :
    bridgeFuture X 0 (nnrealToUnitInterval t) ω = X (min t 1) ω - (1 - ((min t 1 : ℝ≥0) : ℝ)) * X 0 ω := by
  have h1 : (1 : ℝ≥0) - 0 = 1 := tsub_zero 1
  simp only [bridgeFuture, zero_add, h1, one_mul, unitInterval_toNNReal_toI, toI_coe,
    NNReal.coe_zero, sub_zero, Real.sqrt_one, div_one]

/-- There is a version `Y` of `X` that is continuous for every `ω`, adapted, and jointly measurable.
-/
lemma exists_continuous_adapted_version (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Adapted 𝓕 Y ∧ (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ Indistinguishable P X Y ∧
      Measurable (Function.uncurry Y) ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  classical
  let β₀ : I → Ω → ℝ := bridgeFuture X 0
  have hβ₀ : IsBrownianBridgeReal β₀ P := hX.isBrownianBridgeReal 0 (by norm_num)
  let G : Set Ω := {ω | Continuous fun s : I ↦ β₀ s ω} ∩ {ω | ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0}
  have hGcompl : P Gᶜ = 0 := by
    have h1 : P {ω | ¬ Continuous fun s : I ↦ β₀ s ω} = 0 := ae_iff.mp hβ₀.cont
    have h2 : P {ω | ¬ ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0} = 0 := ae_iff.mp hX.eq_zero
    refine measure_mono_null ?_ (measure_union_null h1 h2)
    intro ω hω
    simp only [G, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or] at hω ⊢
    exact hω
  have hG : MeasurableSet G := by
    have := h𝓕.isComplete.out' Gᶜ hGcompl
    simpa using this.compl
  have hG𝓕 (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have := h𝓕.measurableSet_of_null t Gᶜ hGcompl
    simpa using this.compl
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ G then β₀ (nnrealToUnitInterval t) ω + (1 - (nnrealToUnitInterval t : ℝ)) * X 0 ω else 0
  have hY_mem (t : ℝ≥0) (ω : Ω) (hω : ω ∈ G) :
      Y t ω = β₀ (nnrealToUnitInterval t) ω + (1 - (nnrealToUnitInterval t : ℝ)) * X 0 ω := by
    simp only [Y, ite_eq_left hω]
  have hY_notMem (t : ℝ≥0) (ω : Ω) (hω : ω ∉ G) : Y t ω = 0 := by
    simp only [Y, ite_eq_right hω]
  have hYG (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) : Y t ω = X (min t 1) ω := by
    rw [hY_mem t ω hω]
    dsimp only [β₀]
    rw [bridgeFuture_zero_toI, toI_coe]
    ring
  have hYX (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) : Y t ω = X t ω := by
    have hmem : ω ∈ {ω | Continuous fun s : I ↦ β₀ s ω} ∩
        {ω | ∀ t : ℝ≥0, 1 ≤ t → X t ω = 0} := hω
    rw [hYG ω hω t]
    rcases le_total t 1 with ht | ht
    · rw [min_eq_left ht]
    · have h1 : X 1 ω = 0 := hmem.2 1 le_rfl
      rw [min_eq_right ht, h1, hmem.2 t ht]
  have hadapted : Adapted 𝓕 Y := by
    intro t
    have hEq : Y t = G.indicator (fun ω ↦ X (min t 1) ω) := by
      funext ω
      by_cases hω : ω ∈ G
      · rw [hYG ω hω t, Set.indicator_of_mem hω]
      · rw [hY_notMem t ω hω, Set.indicator_of_notMem hω]
    rw [hEq]
    refine Measurable.indicator ?_ (hG𝓕 t)
    exact (hX.adapted (min t 1)).mono (𝓕.mono (min_le_left t 1)) le_rfl
  have hmeas : ∀ t, Measurable (Y t) := fun t ↦ (hadapted t).mono (𝓕.le t) le_rfl
  have hcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ G
    · have hcont1 : Continuous fun t : ℝ≥0 ↦ β₀ (nnrealToUnitInterval t) ω := hω.1.comp continuous_toI
      have hcont2 : Continuous fun t : ℝ≥0 ↦ 1 - (nnrealToUnitInterval t : ℝ) :=
        continuous_const.sub (continuous_subtype_val.comp continuous_toI)
      have hEq : (fun t : ℝ≥0 ↦ Y t ω) =
          fun t ↦ β₀ (nnrealToUnitInterval t) ω + (1 - (nnrealToUnitInterval t : ℝ)) * X 0 ω := by
        funext t
        exact hY_mem t ω hω
      rw [hEq]
      exact hcont1.add (hcont2.mul continuous_const)
    · have hEq : (fun t : ℝ≥0 ↦ Y t ω) = fun _ ↦ 0 := by
        funext t
        exact hY_notMem t ω hω
      rw [hEq]
      exact continuous_const
  have hindist : Indistinguishable P X Y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hGcompl] with ω hω
    have hωG : ω ∈ G := by simpa using hω
    exact fun t ↦ (hYX ω hωG t).symm
  have hae : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hGcompl] with ω hω
    have hωG : ω ∈ G := by simpa using hω
    exact fun t ↦ hYX ω hωG t
  exact ⟨Y, hadapted, hmeas, hcont, hindist,
    measurable_uncurry_of_continuous_of_measurable hcont hmeas, hae⟩

end GoodVersion

/-! ### Integrals over the unit interval for `lebesgueNNReal` -/

section LebesgueNNRealUnitInterval
/-- Under the stated hypotheses, proves `lebesgueNNReal (Set.Ioc (0 : ℝ≥0) 1) < ∞`. -/
lemma lebesgueNNReal_Ioc_unit_lt_top : lebesgueNNReal (Set.Ioc (0 : ℝ≥0) 1) < ∞ := by
  have h : lebesgueNNReal (Set.Ioc (0 : ℝ≥0) 1) =
      ∫⁻ x in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume := by
    rw [← lintegral_indicator_one (μ := lebesgueNNReal) measurableSet_Ioc]
    change (∫⁻ t : ℝ≥0, (Set.Ioc (0 : ℝ≥0) 1).indicator
        (fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞)) t ∂lebesgueNNReal) = _
    rw [lintegral_lebesgueNNReal_eq_setIntegral_toNNReal
      (F := (Set.Ioc (0 : ℝ≥0) 1).indicator (fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞)))]
    have hfun : (fun x : ℝ ↦ (Set.Ioc (0 : ℝ≥0) 1).indicator
        (fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞)) x.toNNReal) =
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) := by
      funext x
      exact indicator_Ioc_toNNReal 0 1 (fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞)) x
    rw [hfun]
    rw [setLIntegral_indicator measurableSet_Ioc]
    have hint : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici (0 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1.le⟩⟩
    rw [hint]
  rw [h, setLIntegral_const, one_mul, Real.volume_Ioc]
  norm_num
private lemma isFiniteMeasure_restrict_lebesgueNNReal_unit :
    IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
  isFiniteMeasure_restrict.2 lebesgueNNReal_Ioc_unit_lt_top.ne

end LebesgueNNRealUnitInterval

/-! ### Integrability of the bridge drift -/

section Integrability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

/-- Cauchy--Schwarz for the `L¹` norm of a square-integrable real variable. -/
lemma integral_abs_le_sqrt_integral_sq {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, |Z ω| ∂P ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂P) := by
  have hZmem : MemLp (fun ω ↦ |Z ω|) (ENNReal.ofReal 2) P := by
    simpa [Real.norm_eq_abs] using hZ.norm
  have honemem : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal 2) P := memLp_const 1
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (ae_of_all _ fun ω ↦ abs_nonneg (Z ω)) (ae_of_all _ fun _ ↦ zero_le_one)
    hZmem honemem
  have hleft : ∫ ω, |Z ω| * (1 : ℝ) ∂P = ∫ ω, |Z ω| ∂P := by simp
  have hright_f : ∫ ω, |Z ω| ^ (2 : ℝ) ∂P = ∫ ω, Z ω ^ 2 ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change |Z ω| ^ (2 : ℝ) = Z ω ^ 2
    rw [Real.rpow_two]
    exact sq_abs (Z ω)
  have hright_g : ∫ ω, (1 : ℝ) ^ (2 : ℝ) ∂P = 1 := by simp
  have hsqrt : (∫ ω, Z ω ^ 2 ∂P) ^ ((2 : ℝ)⁻¹) = Real.sqrt (∫ ω, Z ω ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hleft, hright_f, hright_g] at hholder
  simpa [hsqrt] using hholder

omit [IsProbabilityMeasure P] in
/-- The second moment of `bridgeFuture X 0` at time `s`. -/
lemma integral_sq_bridgeFuture_zero (hX : IsFiltrationBrownianBridge 𝓕 P X) (s : I) :
    ∫ ω, (bridgeFuture X 0 s ω) ^ 2 ∂P = (s : ℝ) * (1 - (s : ℝ)) := by
  let β₀ : I → Ω → ℝ := bridgeFuture X 0
  have hβ₀ : IsPreBrownianBridgeReal β₀ P :=
    (hX.isBrownianBridgeReal 0 (by norm_num)).toIsPreBrownianBridgeReal
  have hG := hβ₀.isGaussianProcess
  have hvar : Var[β₀ s; P] = (s : ℝ) * (1 - (s : ℝ)) := by
    rw [← covariance_self (hG.aemeasurable s), hβ₀.covariance_eval]
    simp only [min_self]
    ring
  rw [← variance_of_integral_eq_zero (hG.aemeasurable s) (hβ₀.integral_eval s)]
  exact hvar

/-- Integrability of `(1 - x)^(-1/2)` on `(0, 1]`. -/
lemma integrableOn_rpow_neg_half_one_sub :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) (Set.Ioc (0 : ℝ) 1) volume := by
  have h_int : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp := h_int.symm.comp_sub_left 1
  have h0 : (1 : ℝ) - 1 = 0 := by norm_num
  have h1 : (1 : ℝ) - 0 = 1 := by norm_num
  rw [h0, h1] at hcomp
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hcomp
private lemma lintegral_ofReal_rpow_neg_half_one_sub_lt_top :
    ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ (-(1 / 2 : ℝ))) ∂volume < ∞ := by
  have hint := integrableOn_rpow_neg_half_one_sub
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
      (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Real.rpow_nonneg (by linarith [hx.2]) _
  have hlin := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [← hlin]
  exact ENNReal.ofReal_lt_top

/-- The drift of a bridge with a jointly measurable version whose paths have variance `s (1 - s)` is
integrable on `(0, 1]` almost surely. -/
lemma ae_integrableOn_div_one_sub_of_measurable
    {W : ℝ≥0 → Ω → ℝ} (hW : Measurable (Function.uncurry W))
    (hWmem : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1, MemLp (W s) 2 P)
    (hWvar : ∀ s ∈ Set.Ioc (0 : ℝ≥0) 1,
      ∫ ω, W s ω ^ 2 ∂P = (s : ℝ) * (1 - (s : ℝ))) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ W s ω / (1 - (s : ℝ)))
      (Set.Ioc (0 : ℝ≥0) 1) lebesgueNNReal := by
  classical
  let F : ℝ≥0 → Ω → ℝ≥0∞ := fun s ω ↦ ‖W s ω / (1 - (s : ℝ))‖ₑ
  have hWmeas : Measurable fun p : ℝ≥0 × Ω ↦ W p.1 p.2 := hW
  have hFmeas : Measurable (Function.uncurry F) := by
    have h2 : Measurable fun p : ℝ≥0 × Ω ↦ (1 : ℝ) - (p.1 : ℝ) := by fun_prop
    change Measurable fun p : ℝ≥0 × Ω ↦ ‖W p.1 p.2 / (1 - (p.1 : ℝ))‖ₑ
    exact (hWmeas.div h2).enorm
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    isFiniteMeasure_restrict_lebesgueNNReal_unit
  have : SFinite (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := inferInstance
  have hF_swap : Measurable (fun p : Ω × ℝ≥0 ↦ F p.2 p.1) := by
    change Measurable ((Function.uncurry F) ∘ Prod.swap)
    exact hFmeas.comp measurable_swap
  have hswap := lintegral_lintegral_swap (μ := P)
    (ν := lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1))
    (f := fun ω s ↦ F s ω) hF_swap.aemeasurable
  have hinner (s : ℝ≥0) (hs : s ∈ Set.Ioc (0 : ℝ≥0) 1) :
      ∫⁻ ω, F s ω ∂P ≤ ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    rcases eq_or_lt_of_le hs.2 with hs1 | hslt
    · have hzero : ∀ ω, F s ω = 0 := by
        intro ω
        simp [F, hs1]
      simp [hzero]
    · have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs.1
      have hs1 : (s : ℝ) < 1 := by exact_mod_cast hslt
      have hpos : 0 < 1 - (s : ℝ) := by linarith
      have hint_abs : Integrable (fun ω ↦ |W s ω|) P :=
        (hWmem s hs).integrable (by norm_num) |>.abs
      have hint_div : Integrable (fun ω ↦ |W s ω| / (1 - (s : ℝ))) P :=
        hint_abs.div_const _
      have hnonneg : 0 ≤ᵐ[P] fun ω ↦ |W s ω| / (1 - (s : ℝ)) :=
        ae_of_all _ fun ω ↦ div_nonneg (abs_nonneg _) hpos.le
      have hconv : (∫⁻ ω, ENNReal.ofReal (|W s ω| / (1 - (s : ℝ))) ∂P) =
          ENNReal.ofReal (∫ ω, |W s ω| / (1 - (s : ℝ)) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hint_div hnonneg).symm
      have hF_eq : (fun ω ↦ ENNReal.ofReal (|W s ω| / (1 - (s : ℝ)))) =
          fun ω ↦ F s ω := by
        funext ω
        simp only [F, Real.enorm_eq_ofReal_abs]
        rw [abs_div, abs_of_pos hpos, ENNReal.ofReal_div_of_pos hpos]
      rw [← hF_eq, hconv]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_div]
      have hcauchy := integral_abs_le_sqrt_integral_sq (hWmem s hs)
      rw [hWvar s hs] at hcauchy
      have hdiv : (∫ ω, |W s ω| ∂P) / (1 - (s : ℝ)) ≤
          Real.sqrt ((s : ℝ) * (1 - (s : ℝ))) / (1 - (s : ℝ)) :=
        div_le_div_of_nonneg_right hcauchy hpos.le
      refine hdiv.trans ?_
      have hstep : Real.sqrt ((s : ℝ) * (1 - (s : ℝ))) / (1 - (s : ℝ)) =
          Real.sqrt (s : ℝ) / Real.sqrt (1 - (s : ℝ)) := by
        rw [Real.sqrt_mul (NNReal.coe_nonneg s : 0 ≤ (s : ℝ))]
        have hsq : 1 - (s : ℝ) = Real.sqrt (1 - (s : ℝ)) ^ 2 := (Real.sq_sqrt hpos.le).symm
        nth_rewrite 2 [hsq]
        have hsqrt_ne : Real.sqrt (1 - (s : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hsqrt_ne]
      rw [hstep]
      have hsqrt_s_le : Real.sqrt (s : ℝ) ≤ 1 :=
        Real.sqrt_le_one.mpr (NNReal.coe_le_coe.mpr hs.2)
      have hsqrt_pos : 0 < Real.sqrt (1 - (s : ℝ)) := Real.sqrt_pos.mpr hpos
      refine (div_le_div_of_nonneg_right hsqrt_s_le hsqrt_pos.le).trans_eq ?_
      rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hpos.le]
  have houter :
      ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, F s ω ∂lebesgueNNReal ∂P ≤
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ENNReal.ofReal ((1 - (s : ℝ)) ^ (-(1 / 2 : ℝ)))
          ∂lebesgueNNReal := by
    have hswap' : (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, F s ω ∂lebesgueNNReal ∂P) =
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ∫⁻ ω, F s ω ∂P ∂lebesgueNNReal := by
      simpa [F] using hswap
    rw [hswap']
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hinner s hs
  have hinner_meas : Measurable (fun ω ↦
      ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, F s ω ∂lebesgueNNReal) :=
    hFmeas.lintegral_prod_left' (μ := lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1))
  have hfinite : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, F s ω ∂lebesgueNNReal ∂P < ∞ := by
    refine lt_of_le_of_lt houter ?_
    rw [setLIntegral_Ioc_lebesgueNNReal_eq]
    refine lt_of_le_of_lt (le_of_eq ?_) lintegral_ofReal_rpow_neg_half_one_sub_lt_top
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.coe_toNNReal x hx.1.le]
  have hae_fin := ae_lt_top' hinner_meas.aemeasurable hfinite.ne
  filter_upwards [hae_fin] with ω hω
  have hmeas : AEStronglyMeasurable (fun s : ℝ≥0 ↦ W s ω / (1 - (s : ℝ)))
      (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) := by
    have hWω : Measurable fun s : ℝ≥0 ↦ W s ω := hW.of_uncurry_right
    exact ((hWω.div (by fun_prop))).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hω' : ∫⁻ s in Set.Ioc (0 : ℝ≥0) 1, ‖W s ω / (1 - (s : ℝ))‖ₑ ∂lebesgueNNReal < ∞ := by
    simpa [F] using hω
  exact hω'

end Integrability

/-! ### The covariance kernel of the Brownian bridge -/

section BridgeKernel

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The kernel of the Brownian bridge covariance: `φ_u(t) = 1 {t ≤ u} - u`. -/
noncomputable def bridgeKernel (u t : ℝ) : ℝ :=
  (if t ≤ u then (1 : ℝ) else 0) - u
/-- Under the stated hypotheses, proves `Measurable (bridgeKernel u)`. -/
lemma measurable_bridgeKernel (u : ℝ) : Measurable (bridgeKernel u) := by
  unfold bridgeKernel
  exact (measurable_const.ite measurableSet_Iic measurable_const).sub measurable_const
private lemma abs_bridgeKernel_le (u t : ℝ) : |bridgeKernel u t| ≤ |u| + 1 := by
  unfold bridgeKernel
  split_ifs with h
  · have h1 : |(1 : ℝ) - u| ≤ 1 + |u| := by
      rw [abs_sub_comm]
      simpa [add_comm] using abs_sub (u : ℝ) 1
    linarith
  · rw [zero_sub, abs_neg]
    linarith [abs_nonneg u]
private lemma intervalIntegrable_bridgeKernel_mul (u v a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ bridgeKernel u t * bridgeKernel v t) volume a b := by
  rw [intervalIntegrable_iff]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ bridgeKernel u t * bridgeKernel v t)
      (volume.restrict (Set.uIoc a b)) :=
    ((measurable_bridgeKernel u).mul (measurable_bridgeKernel v)).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.uIoc a b)),
      ‖bridgeKernel u t * bridgeKernel v t‖ ≤ (|u| + 1) * (|v| + 1) := by
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_bridgeKernel_le u t) (abs_bridgeKernel_le v t) (abs_nonneg _) (by positivity)
  have hfin : volume (Set.uIoc a b) < ∞ := by
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := isFiniteMeasure_restrict.2 hfin.ne
  exact Integrable.of_bound hmeas _ hbound
private lemma integral_bridgeKernel_mul_aux {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    ∫ t in (0 : ℝ)..1, bridgeKernel u t * bridgeKernel v t = u * (1 - v) := by
  have h01' : (∫ t in (0 : ℝ)..1, bridgeKernel u t * bridgeKernel v t) =
      (∫ t in (0 : ℝ)..u, bridgeKernel u t * bridgeKernel v t) +
        (∫ t in u..1, bridgeKernel u t * bridgeKernel v t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_bridgeKernel_mul u v 0 u)
      (intervalIntegrable_bridgeKernel_mul u v u 1)).symm
  have hu1' : (∫ t in u..1, bridgeKernel u t * bridgeKernel v t) =
      (∫ t in u..v, bridgeKernel u t * bridgeKernel v t) +
        (∫ t in v..1, bridgeKernel u t * bridgeKernel v t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_bridgeKernel_mul u v u v)
      (intervalIntegrable_bridgeKernel_mul u v v 1)).symm
  rw [h01', hu1']
  have h1 : ∫ t in (0 : ℝ)..u, bridgeKernel u t * bridgeKernel v t =
      ∫ t in (0 : ℝ)..u, (1 - u) * (1 - v) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hu0 fun t ht ↦ ?_
    have htu : t ≤ u := le_of_lt ht.2
    have htv : t ≤ v := le_of_lt (lt_of_lt_of_le ht.2 huv)
    unfold bridgeKernel
    rw [ite_eq_left htu, ite_eq_left htv]
  have h2 : ∫ t in u..v, bridgeKernel u t * bridgeKernel v t =
      ∫ t in u..v, (-u) * (1 - v) := by
    refine intervalIntegral.integral_congr_Ioo_of_le huv fun t ht ↦ ?_
    have htu : ¬ t ≤ u := not_le.mpr ht.1
    have htv : t ≤ v := le_of_lt ht.2
    unfold bridgeKernel
    rw [ite_eq_right htu, ite_eq_left htv]
    ring
  have h3 : ∫ t in v..1, bridgeKernel u t * bridgeKernel v t =
      ∫ t in v..1, u * v := by
    refine intervalIntegral.integral_congr_Ioo_of_le hv1 fun t ht ↦ ?_
    have htu : ¬ t ≤ u := not_le.mpr (lt_of_le_of_lt huv ht.1)
    have htv : ¬ t ≤ v := not_le.mpr ht.1
    unfold bridgeKernel
    rw [ite_eq_right htu, ite_eq_right htv]
    ring
  rw [h1, h2, h3]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring
private lemma integral_bridgeKernel_mul {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ t in (0 : ℝ)..1, bridgeKernel u t * bridgeKernel v t = min u v - u * v := by
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, integral_bridgeKernel_mul_aux hu0 huv hv1]
    ring
  · have hswap : ∫ t in (0 : ℝ)..1, bridgeKernel u t * bridgeKernel v t =
        ∫ t in (0 : ℝ)..1, bridgeKernel v t * bridgeKernel u t := by
      congr 1 with t
      ring
    rw [hswap, integral_bridgeKernel_mul_aux hv0 hvu hu1, min_eq_right hvu]
    ring

omit [IsProbabilityMeasure P] in
/-- Under the stated hypotheses, proves
`∫ ω, (∑ i, c i * Z (u i) ω) ^ 2 ∂P = ∫ t in (0 : ℝ)..1, (∑ i, c i * bridgeKernel (u i : ℝ) t) ^ 2`.
-/
lemma integral_sq_bridge_linearCombination {Z : I → Ω → ℝ} (hZ : IsPreBrownianBridgeReal Z P)
    {n : ℕ} (u : Fin n → I) (c : Fin n → ℝ) :
    ∫ ω, (∑ i, c i * Z (u i) ω) ^ 2 ∂P =
      ∫ t in (0 : ℝ)..1, (∑ i, c i * bridgeKernel (u i : ℝ) t) ^ 2 := by
  have hZmem : ∀ i, MemLp (Z (u i)) 2 P := fun i ↦
    (hZ.isGaussianProcess.hasGaussianLaw_eval (u i)).memLp_two
  have hint_prod (i j : Fin n) : Integrable (fun ω ↦ Z (u i) ω * Z (u j) ω) P :=
    (hZmem i).integrable_mul (hZmem j)
  have hcov (i j : Fin n) :
      ∫ ω, Z (u i) ω * Z (u j) ω ∂P = min (u i : ℝ) (u j : ℝ) - (u i : ℝ) * (u j : ℝ) := by
    rw [← hZ.covariance_eval (u i) (u j)]
    simp only [covariance]
    have hi : (P[Z (u i)]) = 0 := hZ.integral_eval (u i)
    have hj : (P[Z (u j)]) = 0 := hZ.integral_eval (u j)
    rw [hi, hj]
    simp only [sub_zero]
  have h_expand_fun (ω : Ω) :
      (∑ i, c i * Z (u i) ω) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (Z (u i) ω * Z (u j) ω) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h_expand_kernel (t : ℝ) :
      (∑ i, c i * bridgeKernel (u i : ℝ) t) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (bridgeKernel (u i : ℝ) t * bridgeKernel (u j : ℝ) t) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    ∫ ω, (∑ i, c i * Z (u i) ω) ^ 2 ∂P
        = ∫ ω, ∑ i, ∑ j, (c i * c j) * (Z (u i) ω * Z (u j) ω) ∂P := by
          simp_rw [h_expand_fun]
    _ = ∑ i, ∑ j, (c i * c j) * ∫ ω, Z (u i) ω * Z (u j) ω ∂P := by
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [integral_const_mul]
            · intro j _
              exact (hint_prod i j).const_mul _
          · intro i _
            exact integrable_finsetSum _ fun j _ => (hint_prod i j).const_mul _
    _ = ∑ i, ∑ j, (c i * c j) * (min (u i : ℝ) (u j : ℝ) - (u i : ℝ) * (u j : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hcov i j]
    _ = ∑ i, ∑ j, (c i * c j) *
          ∫ t in (0 : ℝ)..1, bridgeKernel (u i : ℝ) t * bridgeKernel (u j : ℝ) t := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_bridgeKernel_mul (u i).2.1 (u i).2.2 (u j).2.1 (u j).2.2]
    _ = ∑ i, ∑ j, ∫ t in (0 : ℝ)..1,
          (c i * c j) * (bridgeKernel (u i : ℝ) t * bridgeKernel (u j : ℝ) t) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in (0 : ℝ)..1, ∑ i, ∑ j,
          (c i * c j) * (bridgeKernel (u i : ℝ) t * bridgeKernel (u j : ℝ) t) := by
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [intervalIntegral.integral_finsetSum]
            · intro j _
              exact (intervalIntegrable_bridgeKernel_mul (u i : ℝ) (u j : ℝ) 0 1).const_mul _
          · intro i _
            have hsum : IntervalIntegrable (∑ j ∈ (Finset.univ : Finset (Fin n)),
                fun t : ℝ => c i * c j *
                  (bridgeKernel (u i : ℝ) t * bridgeKernel (u j : ℝ) t)) volume 0 1 :=
              IntervalIntegrable.sum _ fun j _ ↦
                (intervalIntegrable_bridgeKernel_mul (u i : ℝ) (u j : ℝ) 0 1).const_mul _
            convert hsum using 1
            funext t
            simp only [Finset.sum_apply]
    _ = ∫ t in (0 : ℝ)..1, (∑ i, c i * bridgeKernel (u i : ℝ) t) ^ 2 := by
          congr 1 with t
          exact (h_expand_kernel t).symm

end BridgeKernel

/-! ### The limiting kernel of the Riemann sums -/

section LimitingKernel

/-- The limiting kernel `1 {t ≤ ρ} + log(1 - min t ρ)`. -/
noncomputable def bridgeKernelLimit (ρ t : ℝ) : ℝ :=
  if t ≤ ρ then 1 + Real.log (1 - t) else Real.log (1 - ρ)
/-- Under the stated hypotheses, proves `IntervalIntegrable f volume a b`. -/
lemma intervalIntegrable_of_bounded_measurable {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    {a b : ℝ} (hC : ∀ x ∈ Set.uIoc a b, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.uIoc a b)) := hf.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (Set.uIoc a b)), ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [Real.norm_eq_abs]
    exact hC x hx
  have hfin : volume (Set.uIoc a b) < ∞ := by
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := isFiniteMeasure_restrict.2 hfin.ne
  exact Integrable.of_bound hmeas _ hbound
private lemma hasDerivAt_mul_one_add_log_sq {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ x * (1 + Real.log x ^ 2)) ((1 + Real.log u) ^ 2) u := by
  have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
  have hsq0 : HasDerivAt (fun x : ℝ ↦ Real.log x * Real.log x)
      (u⁻¹ * Real.log u + Real.log u * u⁻¹) u := hlog.mul hlog
  have hsq : HasDerivAt (fun x : ℝ ↦ Real.log x ^ 2) (2 * Real.log u * u⁻¹) u := by
    convert hsq0 using 1
    · ext x
      ring
    · ring
  have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ) u := hasDerivAt_const u (1 : ℝ)
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.log x ^ 2) (2 * Real.log u * u⁻¹) u := by
    convert hconst.add hsq using 1
    ring
  have hmul : HasDerivAt (fun x : ℝ ↦ x * (1 + Real.log x ^ 2))
      (1 * (1 + Real.log u ^ 2) + u * (2 * Real.log u * u⁻¹)) u := by
    convert (hasDerivAt_id u).mul h1 using 1
    · ext x
      simp [Pi.mul_apply]
    · simp
  convert hmul using 1
  field_simp [hu.ne']
  ring
private lemma integral_log_sq_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ t in (0 : ℝ)..ρ, (1 + Real.log (1 - t)) ^ 2 = ρ - (1 - ρ) * (Real.log (1 - ρ)) ^ 2 := by
  have hpos : 0 < 1 - ρ := by linarith
  have hsub : (∫ t in (0 : ℝ)..ρ, (1 + Real.log (1 - t)) ^ 2) =
      ∫ u in (1 - ρ)..1, (1 + Real.log u) ^ 2 := by
    have := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (1 + Real.log u) ^ 2) (1 : ℝ) (a := 0) (b := ρ)
    simpa [sub_zero] using this
  rw [hsub]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 + Real.log u) ^ 2) (Set.uIcc (1 - ρ) 1) := by
    apply ContinuousOn.pow
    apply ContinuousOn.add continuousOn_const
    refine (Real.continuousOn_log).mono ?_
    intro x hx
    rw [Set.uIcc_of_le (by linarith : 1 - ρ ≤ 1)] at hx
    exact ne_of_gt (lt_of_lt_of_le hpos hx.1)
  have hint : IntervalIntegrable (fun u : ℝ ↦ (1 + Real.log u) ^ 2) volume (1 - ρ) 1 :=
    hcont.intervalIntegrable
  have hderiv : ∀ u ∈ Set.uIcc (1 - ρ) 1,
      HasDerivAt (fun x : ℝ ↦ x * (1 + Real.log x ^ 2)) ((1 + Real.log u) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith : 1 - ρ ≤ 1)] at hu
    exact hasDerivAt_mul_one_add_log_sq (lt_of_lt_of_le hpos hu.1)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one] at hF
  rw [hF]
  ring
/-- Under the stated hypotheses, proves `∫ t in (0 : ℝ)..1, bridgeKernelLimit ρ t ^ 2 = ρ`. -/
lemma integral_Klim_sq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫ t in (0 : ℝ)..1, bridgeKernelLimit ρ t ^ 2 = ρ := by
  have hKlim_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |bridgeKernelLimit ρ t| ≤ 1 + |Real.log (1 - ρ)| := by
    rintro t ⟨ht0, ht1⟩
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
  have hKlim_meas : Measurable fun t : ℝ ↦ bridgeKernelLimit ρ t ^ 2 := by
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
  have hKlim_sq_bdd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      |bridgeKernelLimit ρ x ^ 2| ≤ (1 + |Real.log (1 - ρ)|) ^ 2 := by
    intro x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hb := hKlim_bdd x ⟨hx.1.le, hx.2⟩
    calc |bridgeKernelLimit ρ x ^ 2| = |bridgeKernelLimit ρ x| ^ 2 := by rw [abs_pow]
      _ ≤ (1 + |Real.log (1 - ρ)|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h01 : IntervalIntegrable (fun t : ℝ ↦ bridgeKernelLimit ρ t ^ 2) volume 0 1 :=
    intervalIntegrable_of_bounded_measurable hKlim_meas hKlim_sq_bdd
  have hsplit : (∫ t in (0 : ℝ)..1, bridgeKernelLimit ρ t ^ 2) =
      (∫ t in (0 : ℝ)..ρ, bridgeKernelLimit ρ t ^ 2) + (∫ t in ρ..1, bridgeKernelLimit ρ t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (h01.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hρ0]; exact Set.Icc_subset_Icc le_rfl hρ1.le))
      (h01.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hρ1.le]; exact Set.Icc_subset_Icc hρ0 le_rfl))).symm
  have h1 : (∫ t in (0 : ℝ)..ρ, bridgeKernelLimit ρ t ^ 2) =
      ∫ t in (0 : ℝ)..ρ, (1 + Real.log (1 - t)) ^ 2 := by
    refine intervalIntegral.integral_congr_Ioo_of_le hρ0 fun t ht ↦ ?_
    rw [bridgeKernelLimit, ite_eq_left (le_of_lt ht.2)]
  have h2 : (∫ t in ρ..1, bridgeKernelLimit ρ t ^ 2) =
      ∫ t in ρ..1, (Real.log (1 - ρ)) ^ 2 := by
    refine intervalIntegral.integral_congr_Ioo_of_le hρ1.le fun t ht ↦ ?_
    rw [bridgeKernelLimit, ite_eq_right (not_le.mpr ht.1)]
  have h3 : (∫ t in ρ..1, (Real.log (1 - ρ)) ^ 2) =
      (1 - ρ) * (Real.log (1 - ρ)) ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hsplit, h1, h2, h3, integral_log_sq_one_sub hρ0 hρ1]
  ring

end LimitingKernel

/-! ### Riemann sums converging to the limiting kernel -/

section RiemannKernel
/-- The Riemann-step width `ρ / (N + 1)`. -/
noncomputable def bridgeKernelPartialSumBound (ρ : ℝ) (N : ℕ) : ℝ :=
  ρ / (N + 1 : ℝ)
/-- The `(i + 1)`-st Riemann-grid point for the partial bridge kernel. -/
noncomputable def vPart (ρ : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  ((i : ℕ) + 1 : ℝ) * bridgeKernelPartialSumBound ρ N
/-- The coefficient of the `i`-th bridge kernel in the partial-sum approximation. -/
noncomputable def cPart (ρ : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  bridgeKernelPartialSumBound ρ N / (1 - vPart ρ N i) + (if (i : ℕ) = N then 1 else 0)
/-- The finite Riemann-sum approximation to `bridgeKernelLimit`. -/
noncomputable def bridgeKernelPartialSum (ρ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), cPart ρ N i * bridgeKernel (vPart ρ N i) t
private lemma bridgeKernel_eq_sub_indicator (v t : ℝ) :
    bridgeKernel v t = (1 - v) - if v < t then (1 : ℝ) else 0 := by
  unfold bridgeKernel
  by_cases h : t ≤ v
  · have h' : ¬ v < t := not_lt.mpr h
    rw [ite_eq_left h, ite_eq_right h']
    ring
  · have h' : v < t := lt_of_not_ge h
    rw [ite_eq_right h, ite_eq_left h']
    ring
/-- Under the stated hypotheses, proves
`∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1)`. -/
lemma sum_Icc_one_eq_sum_range_real (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  symm
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le j), Nat.succ_le_of_lt hj⟩
  · intro j₁ _ j₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨j - 1, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro j _
    rfl
/-- Under the stated hypotheses, proves
`(∑ i : Fin M, f ((i : ℕ) + 1)) = ∑ j ∈ Finset.Icc 1 M, f j`. -/
lemma fin_sum_offset_R (f : ℕ → ℝ) (M : ℕ) :
    (∑ i : Fin M, f ((i : ℕ) + 1)) = ∑ j ∈ Finset.Icc 1 M, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) M]
  exact sum_Icc_one_eq_sum_range_real (fun j => f j) M |>.symm
/-- Under the stated hypotheses, proves `0 < bridgeKernelPartialSumBound ρ N`. -/
lemma hPart_pos {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) : 0 < bridgeKernelPartialSumBound ρ N := by
  unfold bridgeKernelPartialSumBound
  positivity
/-- Under the stated hypotheses, proves `0 < vPart ρ N i`. -/
lemma vPart_pos {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (i : Fin (N + 1)) : 0 < vPart ρ N i := by
  unfold vPart
  have := hPart_pos hρ N
  positivity
/-- Under the stated hypotheses, proves `vPart ρ N i ≤ ρ`. -/
lemma vPart_le_rho {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) (i : Fin (N + 1)) :
    vPart ρ N i ≤ ρ := by
  unfold vPart bridgeKernelPartialSumBound
  have hi : ((i : ℕ) + 1 : ℝ) ≤ (N + 1 : ℝ) := by
    have : (i : ℕ) + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
    exact_mod_cast this
  calc ((i : ℕ) + 1 : ℝ) * (ρ / (N + 1 : ℝ))
      ≤ (N + 1 : ℝ) * (ρ / (N + 1 : ℝ)) := by gcongr
    _ = ρ := by field_simp
/-- Under the stated hypotheses, proves `vPart ρ N ⟨N, Nat.lt_succ_self N⟩ = ρ`. -/
lemma vPart_last {ρ : ℝ} (N : ℕ) :
    vPart ρ N ⟨N, Nat.lt_succ_self N⟩ = ρ := by
  unfold vPart bridgeKernelPartialSumBound
  have hcast : ((N : ℕ) + 1 : ℝ) = (N + 1 : ℝ) := by norm_cast
  rw [hcast]
  field_simp
/-- Under the stated hypotheses, `bridgeKernelPartialSum ρ N t` is the indicator of `t ≤ ρ`, minus
`bridgeKernelPartialSumBound ρ N` times the sum over `i` of the numbers `1 / (1 - vPart ρ N i)` with
`vPart ρ N i < t`. -/
lemma KPart_eq_indicator_sub_sum {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) (t : ℝ) :
    bridgeKernelPartialSum ρ N t = (if t ≤ ρ then (1 : ℝ) else 0) -
      bridgeKernelPartialSumBound ρ N * ∑ i : Fin (N + 1),
        (if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0) := by
  classical
  have hlast : (∑ i : Fin (N + 1),
      (if (i : ℕ) = N then (1 : ℝ) else 0) * bridgeKernel (vPart ρ N i) t) =
      bridgeKernel ρ t := by
    rw [Finset.sum_eq_single (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1))]
    · rw [ite_eq_left rfl, one_mul, vPart_last]
    · intro i _ hi
      have hne : (i : ℕ) ≠ N := fun h => hi (Fin.ext h)
      rw [ite_eq_right hne, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hterm : ∀ i : Fin (N + 1),
      (bridgeKernelPartialSumBound ρ N / (1 - vPart ρ N i)) * bridgeKernel (vPart ρ N i) t =
        bridgeKernelPartialSumBound ρ N * (1 - if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0) := by
    intro i
    have hv1 : vPart ρ N i ≠ 1 := by
      have := vPart_le_rho hρ0.le N i
      linarith
    have hsub : (1 : ℝ) - vPart ρ N i ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
    rw [bridgeKernel_eq_sub_indicator]
    by_cases hlt : vPart ρ N i < t
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      field_simp [hsub]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      field_simp [hsub]
      ring
  have hrearr : bridgeKernelPartialSum ρ N t = bridgeKernel ρ t +
      bridgeKernelPartialSumBound ρ N * ∑ i : Fin (N + 1),
        (1 - if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0) := by
    unfold bridgeKernelPartialSum cPart
    calc
      (∑ i : Fin (N + 1), (bridgeKernelPartialSumBound ρ N / (1 - vPart ρ N i) +
          (if (i : ℕ) = N then 1 else 0)) * bridgeKernel (vPart ρ N i) t)
          = ∑ i : Fin (N + 1),
              ((bridgeKernelPartialSumBound ρ N / (1 - vPart ρ N i)) * bridgeKernel (vPart ρ N i) t +
                (if (i : ℕ) = N then 1 else 0) * bridgeKernel (vPart ρ N i) t) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
      _ = (∑ i : Fin (N + 1), (bridgeKernelPartialSumBound ρ N / (1 - vPart ρ N i)) *
              bridgeKernel (vPart ρ N i) t) +
            ∑ i : Fin (N + 1),
              (if (i : ℕ) = N then 1 else 0) * bridgeKernel (vPart ρ N i) t :=
            Finset.sum_add_distrib
      _ = _ := by
            rw [hlast]
            simp_rw [hterm]
            rw [← Finset.mul_sum]
            ring
  rw [hrearr]
  have hsum_one : (∑ i : Fin (N + 1),
      (1 - if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0)) =
      (N + 1 : ℝ) - ∑ i : Fin (N + 1),
        (if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [hsum_one]
  have hhm : bridgeKernelPartialSumBound ρ N * (N + 1 : ℝ) = ρ := by
    unfold bridgeKernelPartialSumBound
    field_simp
  have hphi : bridgeKernel ρ t + ρ = if t ≤ ρ then (1 : ℝ) else 0 := by
    unfold bridgeKernel
    by_cases ht : t ≤ ρ
    · rw [ite_eq_left ht]
      ring
    · rw [ite_eq_right ht]
      ring
  have : bridgeKernelPartialSumBound ρ N * ((N + 1 : ℝ) - ∑ i : Fin (N + 1),
      (if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0)) =
      ρ - bridgeKernelPartialSumBound ρ N * ∑ i : Fin (N + 1),
        (if vPart ρ N i < t then 1 / (1 - vPart ρ N i) else 0) := by
    rw [mul_sub, hhm]
  rw [this]
  linarith

end RiemannKernel

section RiemannBound
private lemma monotoneOn_inv_one_sub {ρ : ℝ} (hρ1 : ρ < 1) :
    MonotoneOn (fun x : ℝ ↦ 1 / (1 - x)) (Set.Icc 0 ρ) := by
  intro x hx y hy hxy
  have hx1 : 0 ≤ x := hx.1
  have hxρ : x ≤ ρ := hx.2
  have hy1 : 0 ≤ y := hy.1
  have hyρ : y ≤ ρ := hy.2
  have hpos : 0 < 1 - y := by linarith
  have hle : 1 - y ≤ 1 - x := by linarith
  exact one_div_le_one_div_of_le hpos hle
/-- Under the stated hypotheses, proves `IntervalIntegrable (fun x : ℝ ↦ 1 / (1 - x)) volume a b`.
-/
lemma intervalIntegrable_inv_one_sub {a b ρ : ℝ} (hab : a ≤ b) (hb : b ≤ ρ) (hρ1 : ρ < 1) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / (1 - x)) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact continuousOn_const.sub continuousOn_id
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.2]
/-- Under the stated hypotheses, proves
`|h * ∑ j ∈ Finset.range m, 1 / (1 - ((j + 1 : ℕ) : ℝ) * h) - ∫ x in (0 : ℝ)..((m : ℝ) * h), 1 / (1 - x)| ≤ h * (1 / (1 - ρ) - 1)`.
-/
lemma abs_riemann_sum_range_inv_one_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : (m : ℝ) * h ≤ ρ) :
    |h * ∑ j ∈ Finset.range m, 1 / (1 - ((j + 1 : ℕ) : ℝ) * h)
        - ∫ x in (0 : ℝ)..((m : ℝ) * h), 1 / (1 - x)|
      ≤ h * (1 / (1 - ρ) - 1) := by
  let g : ℝ → ℝ := fun x ↦ 1 / (1 - x)
  have hmono : MonotoneOn g (Set.Icc 0 ρ) := monotoneOn_inv_one_sub hρ1
  have hterm (j : ℕ) (hj : j ∈ Finset.range m) :
      0 ≤ h * g (((j + 1 : ℕ) : ℝ) * h) -
          ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), g x ∧
        h * g (((j + 1 : ℕ) : ℝ) * h) -
          ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), g x
        ≤ h * (g (((j + 1 : ℕ) : ℝ) * h) - g ((j : ℝ) * h)) := by
    set a : ℝ := (j : ℝ) * h
    set b : ℝ := ((j + 1 : ℕ) : ℝ) * h with hbdef
    have hjlt : j < m := Finset.mem_range.mp hj
    have ha0 : 0 ≤ a := by positivity
    have hbm : b ≤ ρ := by
      have hjle : (j + 1 : ℕ) ≤ m := Nat.succ_le_of_lt hjlt
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjle
      calc b = ((j + 1 : ℕ) : ℝ) * h := rfl
        _ ≤ (m : ℝ) * h := by gcongr
        _ ≤ ρ := hm
    have hab : a ≤ b := by
      have hle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      exact mul_le_mul_of_nonneg_right hle hh.le
    have hba : b - a = h := by
      dsimp [a, b]
      push_cast
      ring
    have hint_g : IntervalIntegrable g volume a b :=
      intervalIntegrable_inv_one_sub hab hbm hρ1
    have hint_cb : IntervalIntegrable (fun _ : ℝ ↦ g b) volume a b := intervalIntegrable_const
    have hint_ca : IntervalIntegrable (fun _ : ℝ ↦ g a) volume a b := intervalIntegrable_const
    have hmem_a : a ∈ Set.Icc 0 ρ := ⟨ha0, hab.trans hbm⟩
    have hmem_b : b ∈ Set.Icc 0 ρ := ⟨ha0.trans hab, hbm⟩
    have hle_b : ∫ x in a..b, g x ≤ ∫ _ in a..b, g b :=
      intervalIntegral.integral_mono_on hab hint_g hint_cb fun x hx =>
        hmono ⟨ha0.trans hx.1, hx.2.trans hbm⟩ hmem_b hx.2
    have hle_a : ∫ _ in a..b, g a ≤ ∫ x in a..b, g x :=
      intervalIntegral.integral_mono_on hab hint_ca hint_g fun x hx =>
        hmono hmem_a ⟨ha0.trans hx.1, hx.2.trans hbm⟩ hx.1
    have hcb : (∫ _ in a..b, g b) = g b * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hca : (∫ _ in a..b, g a) = g a * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hba] at hcb hca
    constructor
    · have : h * g b = g b * h := by ring
      linarith
    · have : h * (g b - g a) = g b * h - g a * h := by ring
      linarith
  have hsum_int : (∑ j ∈ Finset.range m,
        ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), g x) =
      ∫ x in (0 : ℝ)..((m : ℝ) * h), g x := by
    have hint : ∀ k < m, IntervalIntegrable g volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) := by
      intro k hk
      have ha0 : 0 ≤ (k : ℝ) * h := by positivity
      have hbm : ((k + 1 : ℕ) : ℝ) * h ≤ ρ := by
        have hjle : (k + 1 : ℕ) ≤ m := Nat.succ_le_of_lt hk
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjle
        exact (mul_le_mul_of_nonneg_right hcast hh.le).trans hm
      exact intervalIntegrable_inv_one_sub (by
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        exact mul_le_mul_of_nonneg_right hle hh.le) hbm hρ1
    simpa using intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun j : ℕ ↦ (j : ℝ) * h) (n := m) hint
  have htotal : h * ∑ j ∈ Finset.range m, g (((j + 1 : ℕ) : ℝ) * h) -
        ∫ x in (0 : ℝ)..((m : ℝ) * h), g x =
      ∑ j ∈ Finset.range m,
        (h * g (((j + 1 : ℕ) : ℝ) * h) -
          ∫ x in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), g x) := by
    rw [← hsum_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hnonneg : 0 ≤ h * ∑ j ∈ Finset.range m, g (((j + 1 : ℕ) : ℝ) * h) -
      ∫ x in (0 : ℝ)..((m : ℝ) * h), g x := by
    rw [htotal]
    exact Finset.sum_nonneg fun j hj => (hterm j hj).1
  have hle_sum : h * ∑ j ∈ Finset.range m, g (((j + 1 : ℕ) : ℝ) * h) -
        ∫ x in (0 : ℝ)..((m : ℝ) * h), g x ≤
      ∑ j ∈ Finset.range m, h * (g (((j + 1 : ℕ) : ℝ) * h) - g ((j : ℝ) * h)) := by
    rw [htotal]
    exact Finset.sum_le_sum fun j hj => (hterm j hj).2
  have htele : (∑ j ∈ Finset.range m, h * (g (((j + 1 : ℕ) : ℝ) * h) - g ((j : ℝ) * h))) =
      h * (g ((m : ℝ) * h) - g 0) := by
    rw [← Finset.mul_sum]
    congr 1
    simpa using Finset.sum_range_sub (fun j : ℕ ↦ g ((j : ℝ) * h)) m
  have hg_m_le : g ((m : ℝ) * h) ≤ g ρ :=
    hmono ⟨by positivity, hm⟩ ⟨hρ0, le_rfl⟩ hm
  have hg0 : g 0 = 1 := by
    unfold g
    norm_num
  have hfinal : h * (g ((m : ℝ) * h) - g 0) ≤ h * (1 / (1 - ρ) - 1) := by
    have hsub : g ((m : ℝ) * h) - g 0 ≤ 1 / (1 - ρ) - 1 := by
      have hle' : g ((m : ℝ) * h) ≤ 1 / (1 - ρ) := by
        unfold g at hg_m_le ⊢
        exact hg_m_le
      rw [hg0]
      linarith
    exact mul_le_mul_of_nonneg_left hsub hh.le
  have habs : |h * ∑ j ∈ Finset.range m, g (((j + 1 : ℕ) : ℝ) * h) -
      ∫ x in (0 : ℝ)..((m : ℝ) * h), g x| =
      h * ∑ j ∈ Finset.range m, g (((j + 1 : ℕ) : ℝ) * h) -
      ∫ x in (0 : ℝ)..((m : ℝ) * h), g x := abs_of_nonneg hnonneg
  rw [habs]
  exact hle_sum.trans (htele.le.trans hfinal)

end RiemannBound

end Kallenberg.Internal.BrownianCalculus
