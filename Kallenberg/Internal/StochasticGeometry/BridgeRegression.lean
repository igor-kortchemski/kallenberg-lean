/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions

import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.Brownian.BrownianMotion
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Auxiliary results: Brownian regression with the endpoint revealed

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry.BridgeRegression

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

local instance bridgeRegressionSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The drift of the Brownian bridge whose endpoint is revealed: `(W 1 - W t) / (1 - t)` for
`t < 1`, and `0` for `t ≥ 1`. -/
noncomputable def β (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t < 1 then (W 1 ω - W t ω) / (1 - (t : ℝ)) else 0

private lemma nndist_one_sub (r : ℝ≥0) (hr : r < 1) : nndist (1 : ℝ≥0) r = 1 - r := by
  refine NNReal.eq ?_
  rw [coe_nndist, NNReal.dist_eq, NNReal.coe_sub hr.le, NNReal.coe_one]
  have hcast : (r : ℝ) < 1 := by exact_mod_cast hr
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - (r : ℝ) by linarith)]

omit [IsProbabilityMeasure P] in
private lemma lintegral_norm_beta_le (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {r : ℝ≥0} (hr : r < 1) :
    ∫⁻ ω, ‖β W r ω‖ₑ ∂P ≤
      ENNReal.ofReal ((1 - (r : ℝ)) ^ (-(1 / 2 : ℝ))) *
        (∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1) := by
  have hcast : (r : ℝ) < 1 := by exact_mod_cast hr
  have hpos : 0 < 1 - (r : ℝ) := by linarith
  have hβ : (fun ω => ‖β W r ω‖ₑ) =
      fun ω => ENNReal.ofReal ((1 - (r : ℝ))⁻¹) * ‖W 1 ω - W r ω‖ₑ := by
    funext ω
    rw [β, ite_eq_left hr, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    rw [abs_div, abs_of_pos hpos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hβ]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub := Kallenberg.Internal.Brownian.lintegral_edist_rpow_of_isPreBrownianReal
    hw.toIsPreBrownianReal (a := 1) zero_le_one (1 : ℝ≥0) r
  simp only [edist_eq_enorm_sub, ENNReal.rpow_one] at hsub
  rw [hsub]
  rw [edist_nndist, nndist_one_sub r hr]
  have hhalf : ((1 - r : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((1 - (r : ℝ)) ^ (1 / 2 : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hr.le, NNReal.coe_one]
    exact ENNReal.ofReal_rpow_of_nonneg hpos.le (by norm_num)
  rw [hhalf, ← mul_assoc]
  have hmul : ENNReal.ofReal ((1 - (r : ℝ))⁻¹) * ENNReal.ofReal ((1 - (r : ℝ)) ^ (1 / 2 : ℝ)) =
      ENNReal.ofReal ((1 - (r : ℝ)) ^ (-(1 / 2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]
    congr 1
    ring
  rw [hmul]

private lemma intervalIntegrable_one_sub_rpow :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := -(1 / 2 : ℝ))
    (by norm_num)
  have h' := h.comp_sub_left (1 : ℝ) (by norm_num)
  simpa using h'.symm

private lemma integrable_bound_rpow :
    Integrable (fun r : ℝ≥0 => if (r : ℝ) < 1 then (1 - (r : ℝ)) ^ (-(1 / 2 : ℝ)) else 0)
      lebesgueNNReal := by
  have hIoc : IntegrableOn (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      intervalIntegrable_one_sub_rpow
  let h : ℝ → ℝ := (Set.Ioc 0 1).indicator (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ)))
  have hh : Integrable h volume := (integrable_indicator_iff measurableSet_Ioc).2 hIoc
  have hhr : Integrable h (volume.restrict (Set.Ici 0)) :=
    hh.mono_measure Measure.restrict_le_self
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) lebesgueNNReal = volume.restrict (Set.Ici 0) :=
    Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_map_coe
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hcomp : Integrable (h ∘ ((↑) : ℝ≥0 → ℝ)) lebesgueNNReal := by
    rw [← hme.integrable_map_iff]
    rwa [hmap]
  refine hcomp.congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {a : ℝ≥0 | ¬(h ∘ ((↑) : ℝ≥0 → ℝ)) a =
      if (a : ℝ) < 1 then (1 - (a : ℝ)) ^ (-(1 / 2 : ℝ)) else 0} ⊆ {0} := by
    intro r hr
    by_contra hr0
    apply hr
    have hrpos : (0 : ℝ) < r := by
      have : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
      exact lt_of_le_of_ne r.coe_nonneg (Ne.symm this)
    by_cases hr1 : (r : ℝ) < 1
    · have hm : (r : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨hrpos, le_of_lt hr1⟩
      simp [h, Set.indicator_of_mem hm, hr1]
    · by_cases hr_eq : (r : ℝ) = 1
      · have hm : (r : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
          exact ⟨hrpos, le_of_eq hr_eq⟩
        simp [h, hr_eq]
      · have hle : (1 : ℝ) < r := lt_of_le_of_ne (le_of_not_gt hr1) (Ne.symm hr_eq)
        have hm : (r : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := by
          intro hmem
          have hle' : (r : ℝ) ≤ 1 := hmem.2
          linarith
        simp [h, Set.indicator_of_notMem hm, hr1]
  exact measure_mono_null hsub (by simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton (0 : ℝ≥0))

private lemma measurable_beta_prod (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    Measurable (Function.uncurry (β W)) := by
  have hW : Measurable (Function.uncurry W) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  have h1 : Measurable (fun p : ℝ≥0 × Ω => W 1 p.2) := (hm 1).comp measurable_snd
  have hnum : Measurable (fun p : ℝ≥0 × Ω => W 1 p.2 - W p.1 p.2) := h1.sub hW
  have hden : Measurable (fun p : ℝ≥0 × Ω => 1 - (p.1 : ℝ)) :=
    measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst)
  have hdiv : Measurable (fun p : ℝ≥0 × Ω =>
      (W 1 p.2 - W p.1 p.2) / (1 - (p.1 : ℝ))) := hnum.div hden
  have hset : MeasurableSet {p : ℝ≥0 × Ω | p.1 < 1} :=
    measurableSet_lt measurable_fst measurable_const
  have hif : Measurable (fun p : ℝ≥0 × Ω =>
      if p.1 < 1 then (W 1 p.2 - W p.1 p.2) / (1 - (p.1 : ℝ)) else 0) :=
    Measurable.ite hset hdiv measurable_const
  change Measurable fun p : ℝ≥0 × Ω =>
      if p.1 < 1 then (W 1 p.2 - W p.1 p.2) / (1 - (p.1 : ℝ)) else 0
  exact hif

omit [IsProbabilityMeasure P] in
private lemma integrable_beta_fixed (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P) (r : ℝ≥0) :
    Integrable (fun ω => β W r ω) P := by
  by_cases hr : r < 1
  · have hg : HasGaussianLaw (fun ω => W 1 ω - W r ω) P :=
      (hw.toIsPreBrownianReal.hasLaw_sub (1 : ℝ≥0) r).hasGaussianLaw
    have hint : Integrable (fun ω => W 1 ω - W r ω) P := hg.integrable
    have hβeq : (fun ω => β W r ω) =
        fun ω => (1 - (r : ℝ))⁻¹ * (W 1 ω - W r ω) := by
      funext ω
      simp [β, hr, div_eq_mul_inv]
      ring
    rw [hβeq]
    exact hint.const_mul _
  · have hβeq : (fun ω => β W r ω) = fun _ => 0 := by
      funext ω
      simp [β, hr]
    rw [hβeq]
    exact integrable_zero _ _ _

private lemma integrable_beta_prod (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) :
    Integrable (fun p : ℝ≥0 × Ω => β W p.1 p.2) (lebesgueNNReal.prod P) := by
  have hmeas : Measurable (Function.uncurry (β W)) := measurable_beta_prod W hm hc
  change Integrable (Function.uncurry (β W)) (lebesgueNNReal.prod P)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · filter_upwards with r
    exact integrable_beta_fixed W hw r
  · let C : ℝ := (∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1).toReal
    let g : ℝ≥0 → ℝ := fun r => if (r : ℝ) < 1 then (1 - (r : ℝ)) ^ (-(1 / 2 : ℝ)) else 0
    have hgint : Integrable g lebesgueNNReal := integrable_bound_rpow
    have hCint : Integrable (fun r => C * g r) lebesgueNNReal := hgint.const_mul C
    have hsm : AEStronglyMeasurable (fun r : ℝ≥0 => ∫ ω, ‖β W r ω‖ ∂P) lebesgueNNReal :=
      (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    refine hCint.mono' hsm ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg (Function.uncurry (β W) (r, x)))]
    change ∫ x : Ω, ‖β W r x‖ ∂P ≤ C * g r
    by_cases hr : r < 1
    · have hmβ : Measurable (fun ω => β W r ω) := by
        simp only [β, ite_eq_left hr]
        exact ((hm 1).sub (hm r)).div_const _
      rw [integral_norm_eq_lintegral_enorm hmβ.aestronglyMeasurable]
      have hbound := lintegral_norm_beta_le W hw hr
      have hCfin : (∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1) ≠ ∞ := by
        simpa using Kallenberg.Internal.Brownian.lintegral_enorm_rpow_gaussianReal_ne_top
          (a := 1) zero_lt_one
      have hfin : ENNReal.ofReal ((1 - (r : ℝ)) ^ (-(1 / 2 : ℝ))) *
          (∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCfin
      have hle := ENNReal.toReal_mono hfin hbound
      have hcast : (r : ℝ) < 1 := by exact_mod_cast hr
      have hpos : 0 < 1 - (r : ℝ) := by linarith
      have hpow : 0 ≤ (1 - (r : ℝ)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow] at hle
      simpa [g, hr, C, mul_comm] using hle
    · have hβ0 : ∀ ω, β W r ω = 0 := fun ω => by simp [β, hr]
      simp [g, hr, hβ0]

private lemma integrable_beta_ae_paths (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, Integrable (fun s ↦ β W s ω) lebesgueNNReal := by
  have hf := integrable_beta_prod W hm hc hw
  exact hf.prod_left_ae

private lemma integrable_beta_integral (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) (t : ℝ≥0) :
    Integrable (fun ω => ∫ r in Set.Ioc 0 t, β W r ω ∂lebesgueNNReal) P := by
  have hf : Integrable (Function.uncurry (β W)) (lebesgueNNReal.prod P) := by
    change Integrable (fun p : ℝ≥0 × Ω => β W p.1 p.2) (lebesgueNNReal.prod P)
    exact integrable_beta_prod W hm hc hw
  let μ : Measure ℝ≥0 := lebesgueNNReal.restrict (Set.Ioc 0 t)
  have hf' : Integrable (Function.uncurry (β W)) (μ.prod P) := by
    have hprod : μ.prod P = (lebesgueNNReal.prod P).restrict (Set.Ioc 0 t ×ˢ Set.univ) := by
      dsimp [μ]
      conv_lhs => rw [← Measure.restrict_univ (μ := P)]
      exact Measure.prod_restrict (Set.Ioc 0 t) Set.univ
    rw [hprod]
    exact hf.mono_measure Measure.restrict_le_self
  have hInt := hf'.integral_prod_right
  simpa [μ, Function.uncurry] using hInt

private noncomputable def joinedFiltration (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t)) :
    Filtration ℝ≥0 m :=
  Filtration.natural W (fun t ↦ (hm t).stronglyMeasurable) ⊔
    Filtration.const ℝ≥0 (MeasurableSpace.comap (W 1) inferInstance) (hm 1).comap_le

private lemma natural_le_joined (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t)) :
    Filtration.natural W (fun t ↦ (hm t).stronglyMeasurable) ≤ joinedFiltration W hm :=
  le_sup_left

private lemma comap_one_le_joined (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t)) (s : ℝ≥0) :
    MeasurableSpace.comap (W 1) inferInstance ≤ joinedFiltration W hm s :=
  le_sup_right

private lemma measurable_W_joined (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t)) (s : ℝ≥0) :
    Measurable[joinedFiltration W hm s] (W s) := by
  have h := (Filtration.stronglyAdapted_natural (u := W)
    (fun t ↦ (hm t).stronglyMeasurable)) s
  exact (h.measurable.mono (natural_le_joined W hm s) le_rfl)

private lemma measurable_one_joined (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t)) (s : ℝ≥0) :
    Measurable[joinedFiltration W hm s] (W 1) := by
  exact (comap_measurable (W 1)).mono (comap_one_le_joined W hm s) le_rfl

private noncomputable def pastCoord (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) :
    ((Set.Iic s) ⊕ Unit) → Ω → ℝ :=
  Sum.elim (fun u : Set.Iic s => W u.1) (fun _ => W 1)

private lemma joined_eq_comap_past (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t)) (s : ℝ≥0) :
    joinedFiltration W hm s =
      MeasurableSpace.comap (fun ω u => pastCoord W s u ω) inferInstance := by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · rw [Filtration.natural_eq_comap]
      have hproj : Measurable (fun f : (((Set.Iic s) ⊕ Unit) → ℝ) =>
          fun i : Set.Iic s => f (Sum.inl i)) :=
        measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inl i)
      have hcomp : (fun ω (i : Set.Iic s) => W i.1 ω) =
          (fun f : (((Set.Iic s) ⊕ Unit) → ℝ) => fun i : Set.Iic s => f (Sum.inl i)) ∘
            (fun ω u => pastCoord W s u ω) := by
        funext ω i
        rfl
      have hres : Measurable[MeasurableSpace.comap
          (fun ω u => pastCoord W s u ω) inferInstance]
          (fun ω (i : Set.Iic s) => W i.1 ω) := by
        rw [hcomp]
        exact hproj.comp (comap_measurable (fun ω u => pastCoord W s u ω))
      exact Measurable.comap_le hres
    · have hproj : Measurable (fun f : (((Set.Iic s) ⊕ Unit) → ℝ) => f (Sum.inr ())) :=
        measurable_pi_apply (Sum.inr ())
      have h1 : Measurable[MeasurableSpace.comap
          (fun ω u => pastCoord W s u ω) inferInstance] (W 1) := by
        have hcomp : W 1 = (fun f : (((Set.Iic s) ⊕ Unit) → ℝ) => f (Sum.inr ())) ∘
            (fun ω u => pastCoord W s u ω) := by
          funext ω
          rfl
        rw [hcomp]
        exact hproj.comp (comap_measurable (fun ω u => pastCoord W s u ω))
      exact Measurable.comap_le h1
  · refine Measurable.comap_le ?_
    let _ : MeasurableSpace Ω := joinedFiltration W hm s
    refine measurable_pi_iff.2 ?_
    rintro (u | ⟨⟩)
    · exact (measurable_W_joined W hm u.1).mono
        ((joinedFiltration W hm).mono u.2) le_rfl
    · exact measurable_one_joined W hm s

private noncomputable def residual (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  W t ω - W s ω - ((t : ℝ) - (s : ℝ)) * β W s ω

omit [IsProbabilityMeasure P] in
private lemma memLp_W (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P) (r : ℝ≥0) :
    MemLp (W r) 2 P :=
  (hw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval r).memLp_two

private lemma covariance_residual_eval (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {s t v : ℝ≥0} (hs : s < 1) (hst : s ≤ t) (ht : t ≤ 1) (hv : v ≤ s ∨ v = 1) :
    cov[residual W s t, W v; P] = 0 := by
  have hL2 := memLp_W W hw
  have hWv : MemLp (W v) 2 P := hL2 v
  let c : ℝ := ((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))
  let A : Ω → ℝ := fun ω => W t ω - W s ω
  let B : Ω → ℝ := fun ω => W 1 ω - W s ω
  have hA : MemLp A 2 P := (hL2 t).sub (hL2 s)
  have hB : MemLp B 2 P := (hL2 1).sub (hL2 s)
  have hR : residual W s t = fun ω => A ω - c * B ω := by
    funext ω
    simp only [residual, β, ite_eq_left hs, A, B, c]
    ring
  rw [hR]
  rw [covariance_fun_sub_left hA (hB.const_mul c) hWv]
  rw [covariance_const_mul_left c]
  have hcovA : cov[A, W v; P] = cov[W t, W v; P] - cov[W s, W v; P] := by
    exact covariance_fun_sub_left (hL2 t) (hL2 s) hWv
  have hcovB : cov[B, W v; P] = cov[W 1, W v; P] - cov[W s, W v; P] := by
    exact covariance_fun_sub_left (hL2 1) (hL2 s) hWv
  rw [hcovA, hcovB]
  rw [hw.toIsPreBrownianReal.covariance_eval t v,
    hw.toIsPreBrownianReal.covariance_eval s v,
    hw.toIsPreBrownianReal.covariance_eval 1 v]
  rcases hv with hv | rfl
  · have hmin_tv : min t v = v := min_eq_right (hv.trans hst)
    have hmin_sv : min s v = v := min_eq_right hv
    have hmin_1v : min 1 v = v := min_eq_right (hv.trans (le_of_lt hs))
    rw [hmin_tv, hmin_sv, hmin_1v]
    simp
  · have hmin_t1 : min t 1 = t := min_eq_left ht
    have hmin_s1 : min s 1 = s := min_eq_left (le_of_lt hs)
    have hden : (1 : ℝ) - (s : ℝ) ≠ 0 := by
      have hcast : (s : ℝ) < 1 := by exact_mod_cast hs
      linarith
    rw [hmin_t1, hmin_s1]
    simp only [min_self, c]
    push_cast
    field_simp [hden]
    ring

omit [IsProbabilityMeasure P] in
private lemma isGaussianProcess_past (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P) (s : ℝ≥0) :
    IsGaussianProcess (pastCoord W s) P := by
  refine hw.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess ?_
  rintro (i | ⟨⟩)
  · refine ⟨{i.1}, ContinuousLinearMap.proj ⟨i.1, by simp⟩, fun ω => ?_⟩
    simp [pastCoord]
  · refine ⟨{1}, ContinuousLinearMap.proj ⟨1, by simp⟩, fun ω => ?_⟩
    simp [pastCoord]

omit [IsProbabilityMeasure P] in
private lemma isGaussianProcess_residual_past (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hs : s < 1) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => residual W s t) (pastCoord W s)) P := by
  classical
  have hden : (1 : ℝ) - (s : ℝ) ≠ 0 := by
    have hcast : (s : ℝ) < 1 := by exact_mod_cast hs
    linarith
  let I : Finset ℝ≥0 := {1, s, t}
  let c : ℝ := ((t : ℝ) - (s : ℝ)) / (1 - (s : ℝ))
  let L : (I → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj ⟨t, by simp [I]⟩) -
    (ContinuousLinearMap.proj ⟨s, by simp [I]⟩) -
    c • ((ContinuousLinearMap.proj ⟨1, by simp [I]⟩) -
      (ContinuousLinearMap.proj ⟨s, by simp [I]⟩))
  have hres : ∀ ω, residual W s t ω = L (I.restrict fun x => W x ω) := by
    intro ω
    simp only [L, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Finset.restrict_def]
    change residual W s t ω = W t ω - W s ω - c * (W 1 ω - W s ω)
    simp only [residual, β, ite_eq_left hs, c]
    rw [div_mul_eq_mul_div, mul_div_assoc]
  refine hw.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess ?_
  rintro (⟨⟩ | v)
  · exact ⟨I, L, fun ω => hres ω⟩
  · cases v with
    | inl i =>
      refine ⟨{i.1}, ContinuousLinearMap.proj ⟨i.1, by simp⟩, fun ω => ?_⟩
      simp [pastCoord]
    | inr u =>
      refine ⟨{1}, ContinuousLinearMap.proj ⟨1, by simp⟩, fun ω => ?_⟩
      simp [pastCoord]

private lemma covariance_residual_past (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hs : s < 1) (hst : s ≤ t) (ht : t ≤ 1) (v : (Set.Iic s) ⊕ Unit) :
    cov[residual W s t, pastCoord W s v; P] = 0 := by
  cases v with
  | inl i =>
    have hv : (i : ℝ≥0) ≤ s ∨ (i : ℝ≥0) = 1 := Or.inl i.2
    simpa [pastCoord] using covariance_residual_eval W hw hs hst ht hv
  | inr u =>
    have hv : (1 : ℝ≥0) ≤ s ∨ (1 : ℝ≥0) = 1 := Or.inr rfl
    simpa [pastCoord] using covariance_residual_eval W hw hs hst ht hv

private lemma indep_residual_past (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hs : s < 1) (hst : s ≤ t) (ht : t ≤ 1) :
    IndepFun (residual W s t) (fun ω v => pastCoord W s v ω) P := by
  let X : Unit → Ω → ℝ := fun _ => residual W s t
  let Y : ((Set.Iic s) ⊕ Unit) → Ω → ℝ := pastCoord W s
  have hXY : IsGaussianProcess (Sum.elim X Y) P :=
    isGaussianProcess_residual_past W hw hs
  have mX : ∀ u : Unit, AEMeasurable (X u) P :=
    fun _ => (hXY.hasGaussianLaw_eval (Sum.inl ())).aemeasurable
  have mY : ∀ v, AEMeasurable (Y v) P :=
    fun v => (hXY.hasGaussianLaw_eval (Sum.inr v)).aemeasurable
  have hcov : ∀ (u : Unit) (v : (Set.Iic s) ⊕ Unit), cov[X u, Y v; P] = 0 :=
    fun _ v => covariance_residual_past W hw hs hst ht v
  have hind := hXY.indepFun_of_covariance_eq_zero mX mY hcov
  have hproj : Measurable (fun f : Unit → ℝ => f ()) := measurable_pi_apply ()
  have hcomp := hind.comp hproj measurable_id
  simpa [X, Y, Function.comp_def] using hcomp

private lemma covariance_increment_eval (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {u t v : ℝ≥0} (h1u : 1 ≤ u) (hut : u ≤ t) (hv : v ≤ u ∨ v = 1) :
    cov[fun ω => W t ω - W u ω, W v; P] = 0 := by
  have hL2 := memLp_W W hw
  have hcov : cov[fun ω => W t ω - W u ω, W v; P] =
      cov[W t, W v; P] - cov[W u, W v; P] :=
    covariance_fun_sub_left (hL2 t) (hL2 u) (hL2 v)
  rw [hcov, hw.toIsPreBrownianReal.covariance_eval t v,
    hw.toIsPreBrownianReal.covariance_eval u v]
  rcases hv with hv | rfl
  · have hmin_tv : min t v = v := min_eq_right (hv.trans hut)
    have hmin_uv : min u v = v := min_eq_right hv
    rw [hmin_tv, hmin_uv]
    simp
  · have hmin_t1 : min t 1 = 1 := by
      exact min_eq_right (h1u.trans hut)
    have hmin_u1 : min u 1 = 1 := min_eq_right h1u
    rw [hmin_t1, hmin_u1]
    simp

private lemma covariance_increment_past (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {s u t : ℝ≥0} (hsu : s ≤ u) (h1u : 1 ≤ u) (hut : u ≤ t) (v : (Set.Iic s) ⊕ Unit) :
    cov[fun ω => W t ω - W u ω, pastCoord W s v; P] = 0 := by
  cases v with
  | inl i =>
    have hv : (i : ℝ≥0) ≤ u ∨ (i : ℝ≥0) = 1 := Or.inl (i.2.trans hsu)
    simpa [pastCoord] using covariance_increment_eval W hw h1u hut hv
  | inr _ =>
    have hv : (1 : ℝ≥0) ≤ u ∨ (1 : ℝ≥0) = 1 := Or.inr rfl
    simpa [pastCoord] using covariance_increment_eval W hw h1u hut hv

omit [IsProbabilityMeasure P] in
private lemma isGaussianProcess_increment_past (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    (s u t : ℝ≥0) :
    IsGaussianProcess (Sum.elim (fun _ : Unit => fun ω => W t ω - W u ω)
      (pastCoord W s)) P := by
  classical
  refine hw.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess ?_
  rintro (⟨⟩ | v)
  · refine ⟨{t, u}, ContinuousLinearMap.proj ⟨t, by simp⟩ -
      ContinuousLinearMap.proj ⟨u, by simp⟩, fun ω => ?_⟩
    simp [sub_apply]
  · cases v with
    | inl i =>
      refine ⟨{i.1}, ContinuousLinearMap.proj ⟨i.1, by simp⟩, fun ω => ?_⟩
      simp [pastCoord]
    | inr _ =>
      refine ⟨{1}, ContinuousLinearMap.proj ⟨1, by simp⟩, fun ω => ?_⟩
      simp [pastCoord]

private lemma indep_increment_past (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {s u t : ℝ≥0} (hsu : s ≤ u) (h1u : 1 ≤ u) (hut : u ≤ t) :
    IndepFun (fun ω => W t ω - W u ω) (fun ω v => pastCoord W s v ω) P := by
  let X : Unit → Ω → ℝ := fun _ ω => W t ω - W u ω
  let Y : ((Set.Iic s) ⊕ Unit) → Ω → ℝ := pastCoord W s
  have hXY : IsGaussianProcess (Sum.elim X Y) P :=
    isGaussianProcess_increment_past W hw s u t
  have mX : ∀ u : Unit, AEMeasurable (X u) P :=
    fun _ => (hXY.hasGaussianLaw_eval (Sum.inl ())).aemeasurable
  have mY : ∀ v, AEMeasurable (Y v) P :=
    fun v => (hXY.hasGaussianLaw_eval (Sum.inr v)).aemeasurable
  have hcov : ∀ (u : Unit) (v : (Set.Iic s) ⊕ Unit), cov[X u, Y v; P] = 0 :=
    fun _ v => covariance_increment_past W hw hsu h1u hut v
  have hind := hXY.indepFun_of_covariance_eq_zero mX mY hcov
  have hproj : Measurable (fun f : Unit → ℝ => f ()) := measurable_pi_apply ()
  have hcomp := hind.comp hproj measurable_id
  simpa [X, Y, Function.comp_def] using hcomp

omit [IsProbabilityMeasure P] in
private lemma setIntegral_eq_zero_of_indep_past (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    {s : ℝ≥0} {Z : Ω → ℝ} (hZ : AEMeasurable Z P) (hzero : ∫ ω, Z ω ∂P = 0)
    (h : IndepFun Z (fun ω v => pastCoord W s v ω) P)
    {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, Z ω ∂P = 0 := by
  have h1 : Indep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap (fun ω v => pastCoord W s v ω) inferInstance) P :=
    (IndepFun_iff_Indep Z (fun ω v => pastCoord W s v ω) P).mp h
  have h2 : MeasurableSpace.comap (fun ω v => pastCoord W s v ω) inferInstance =
      joinedFiltration W hm s := (joined_eq_comap_past W hm s).symm
  rw [h2] at h1
  have hInd : Indep (joinedFiltration W hm s) (MeasurableSpace.comap Z inferInstance) P := h1.symm
  have hset := Indep.setIntegral_eq_mul (m := joinedFiltration W hm s) (mΩ := m)
    (X := Z) (f := fun x : ℝ => x) (P := P)
    ((joinedFiltration W hm).le s) hInd hZ hA aestronglyMeasurable_id
  simpa [hzero] using hset

omit [IsProbabilityMeasure P] in
private lemma integrable_W (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P) (r : ℝ≥0) :
    Integrable (W r) P :=
  (hw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval r).integrable

omit [IsProbabilityMeasure P] in
private lemma integral_beta_eq_zero (W : ℝ≥0 → Ω → ℝ) (hw : IsBrownianReal W P)
    {s : ℝ≥0} (hs : s < 1) : ∫ ω, β W s ω ∂P = 0 := by
  have heq : (fun ω => β W s ω) =
      fun ω => (1 - (s : ℝ))⁻¹ * (W 1 ω - W s ω) := by
    funext ω
    simp [β, hs, div_eq_mul_inv]
    ring
  rw [heq, integral_const_mul]
  have hsub : ∫ ω, (W 1 - W s) ω ∂P = (∫ ω, W 1 ω ∂P) - ∫ ω, W s ω ∂P :=
    integral_sub (integrable_W W hw 1) (integrable_W W hw s)
  change (1 - (s : ℝ))⁻¹ * ∫ ω, (W 1 - W s) ω ∂P = 0
  rw [hsub, hw.toIsPreBrownianReal.integral_eval 1,
    hw.toIsPreBrownianReal.integral_eval s]
  ring

private lemma setIntegral_W_sub_eq_beta (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hs : s < 1) (hst : s ≤ t) (ht : t ≤ 1)
    {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, (W t ω - W s ω) ∂P =
      ((t : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := by
  have hWt : Integrable (W t) P := integrable_W W hw t
  have hWs : Integrable (W s) P := integrable_W W hw s
  have hβs : Integrable (β W s) P := integrable_beta_fixed W hw s
  have hGaussR := isGaussianProcess_residual_past W hw (t := t) hs
  have hZ : AEMeasurable (residual W s t) P :=
    (hGaussR.hasGaussianLaw_eval (Sum.inl ())).aemeasurable
  have hzeroR : ∫ ω, residual W s t ω ∂P = 0 := by
    change ∫ ω, (W t - W s) ω - (fun x => ((t : ℝ) - (s : ℝ)) * β W s x) ω ∂P = 0
    rw [integral_sub (hWt.sub hWs) (hβs.const_mul ((t : ℝ) - (s : ℝ)))]
    have hsubW : ∫ a, (W t - W s) a ∂P =
        (∫ a, W t a ∂P) - ∫ a, W s a ∂P := integral_sub hWt hWs
    rw [hsubW, integral_const_mul]
    rw [hw.toIsPreBrownianReal.integral_eval t,
      hw.toIsPreBrownianReal.integral_eval s]
    rw [integral_beta_eq_zero W hw hs]
    ring
  have hzeroA : ∫ ω in A, residual W s t ω ∂P = 0 :=
    setIntegral_eq_zero_of_indep_past W hm hZ hzeroR
      (indep_residual_past W hw hs hst ht) hA
  have hlin : ∫ ω in A, residual W s t ω ∂P =
      (∫ ω in A, (W t ω - W s ω) ∂P) -
        ((t : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := by
    change ∫ ω in A, ((W t - W s) ω -
      (fun x => ((t : ℝ) - (s : ℝ)) * β W s x) ω) ∂P =
        (∫ ω in A, (W t - W s) ω ∂P) -
          ((t : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P
    rw [integral_sub (hWt.integrableOn.sub hWs.integrableOn)
      ((hβs.const_mul ((t : ℝ) - (s : ℝ))).integrableOn)]
    have hsubW : ∫ a in A, (W t - W s) a ∂P =
        (∫ a in A, W t a ∂P) - ∫ a in A, W s a ∂P :=
      integral_sub hWt.integrableOn hWs.integrableOn
    rw [hsubW, integral_const_mul]
  rw [hlin] at hzeroA
  linarith

private lemma setIntegral_beta_eq (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hw : IsBrownianReal W P) {s r : ℝ≥0} (hs : s < 1) (hsr : s ≤ r) (hr : r < 1)
    {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, β W r ω ∂P = ∫ ω in A, β W s ω ∂P := by
  have hr1 : r ≤ 1 := le_of_lt hr
  have hβr : Integrable (β W r) P := integrable_beta_fixed W hw r
  have hW1 : Integrable (W 1) P := integrable_W W hw 1
  have hWr : Integrable (W r) P := integrable_W W hw r
  have hWs : Integrable (W s) P := integrable_W W hw s
  have h1s := setIntegral_W_sub_eq_beta W hm hw hs (le_of_lt hs) le_rfl hA
  have hrs := setIntegral_W_sub_eq_beta W hm hw hs hsr hr1 hA
  have hW1Ws : ∫ ω in A, (W 1 ω - W s ω) ∂P =
      (∫ ω in A, W 1 ω ∂P) - ∫ ω in A, W s ω ∂P := by
    simpa only [Pi.sub_apply] using
      integral_sub (μ := P.restrict A) (f := fun ω => W 1 ω) (g := fun ω => W s ω)
        hW1.integrableOn hWs.integrableOn
  have hWrWs : ∫ ω in A, (W r ω - W s ω) ∂P =
      (∫ ω in A, W r ω ∂P) - ∫ ω in A, W s ω ∂P := by
    simpa only [Pi.sub_apply] using
      integral_sub (μ := P.restrict A) (f := fun ω => W r ω) (g := fun ω => W s ω)
        hWr.integrableOn hWs.integrableOn
  have hW1Wr : ∫ ω in A, (W 1 ω - W r ω) ∂P =
      (∫ ω in A, W 1 ω ∂P) - ∫ ω in A, W r ω ∂P := by
    simpa only [Pi.sub_apply] using
      integral_sub (μ := P.restrict A) (f := fun ω => W 1 ω) (g := fun ω => W r ω)
        hW1.integrableOn hWr.integrableOn
  have hI1s : (∫ ω in A, W 1 ω ∂P) - ∫ ω in A, W s ω ∂P =
      ((1 : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := by
    rw [← hW1Ws]; exact h1s
  have hIrs : (∫ ω in A, W r ω ∂P) - ∫ ω in A, W s ω ∂P =
      ((r : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := by
    rw [← hWrWs]; exact hrs
  have hI1r : (∫ ω in A, W 1 ω ∂P) - ∫ ω in A, W r ω ∂P =
      ((1 : ℝ) - (r : ℝ)) * ∫ ω in A, β W s ω ∂P := by
    linarith
  have hβr_eq : (fun ω => β W r ω) =
      fun ω => (1 - (r : ℝ))⁻¹ * (W 1 ω - W r ω) := by
    funext ω
    simp [β, hr, div_eq_mul_inv]
    ring
  have hden : (1 : ℝ) - (r : ℝ) ≠ 0 := by
    have hcast : (r : ℝ) < 1 := by exact_mod_cast hr
    linarith
  calc
    ∫ ω in A, β W r ω ∂P
        = ∫ ω in A, (1 - (r : ℝ))⁻¹ * (W 1 ω - W r ω) ∂P := by
            rw [hβr_eq]
    _ = (1 - (r : ℝ))⁻¹ * ∫ ω in A, (W 1 ω - W r ω) ∂P := integral_const_mul ..
    _ = (1 - (r : ℝ))⁻¹ * (((1 : ℝ) - (r : ℝ)) * ∫ ω in A, β W s ω ∂P) := by
            rw [hW1Wr, hI1r]
    _ = ∫ ω in A, β W s ω ∂P := by
            rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]

private lemma setIntegral_integral_beta (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hs : s < 1) (hst : s ≤ t) (ht : t ≤ 1)
    {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, (∫ r in Set.Ioc s t, β W r ω ∂lebesgueNNReal) ∂P =
      ((t : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := by
  let S : Set ℝ≥0 := Set.Ioc s t
  let g : ℝ≥0 × Ω → ℝ := Function.uncurry (β W)
  have hg : Integrable g (lebesgueNNReal.prod P) := by
    change Integrable (fun p : ℝ≥0 × Ω => β W p.1 p.2) (lebesgueNNReal.prod P)
    exact integrable_beta_prod W hm hc hw
  have hgswap : Integrable (g ∘ Prod.swap) (P.prod lebesgueNNReal) := hg.swap
  have hgSon : IntegrableOn (g ∘ Prod.swap) (A ×ˢ S) (P.prod lebesgueNNReal) :=
    hgswap.mono_measure Measure.restrict_le_self
  have hgOn : IntegrableOn g (S ×ˢ A) (lebesgueNNReal.prod P) :=
    hg.mono_measure Measure.restrict_le_self
  have hswap : ∫ ω in A, (∫ r in S, β W r ω ∂lebesgueNNReal) ∂P =
      ∫ r in S, ∫ ω in A, β W r ω ∂P ∂lebesgueNNReal := by
    calc
      ∫ ω in A, (∫ r in S, β W r ω ∂lebesgueNNReal) ∂P
          = ∫ z in A ×ˢ S, (g ∘ Prod.swap) z ∂(P.prod lebesgueNNReal) := by
              rw [setIntegral_prod (g ∘ Prod.swap) hgSon]
              simp [g, Function.uncurry, Prod.swap]
      _ = ∫ z in S ×ˢ A, g z ∂(lebesgueNNReal.prod P) := by
              exact setIntegral_prod_swap S A g
      _ = ∫ r in S, ∫ ω in A, β W r ω ∂P ∂lebesgueNNReal := by
              rw [setIntegral_prod g hgOn]
              simp [g]
  have hcongr : ∫ r in S, (∫ ω in A, β W r ω ∂P) ∂lebesgueNNReal =
      ∫ r in S, (∫ ω in A, β W s ω ∂P) ∂lebesgueNNReal := by
    apply integral_congr_ae
    dsimp only [S]
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc, ae_iff]
    have hsub : {a : ℝ≥0 | ¬(a ∈ Set.Ioc s t →
        ∫ ω in A, β W a ω ∂P = ∫ ω in A, β W s ω ∂P)} ⊆ {1} := by
      intro r hr
      simp only [Set.mem_ofPred_eq, not_imp] at hr
      rcases hr with ⟨hrIoc, hne⟩
      by_contra hr1
      apply hne
      have hsr : s ≤ r := hrIoc.1.le
      have hrlt : r < 1 := lt_of_le_of_ne (hrIoc.2.trans ht) hr1
      exact setIntegral_beta_eq W hm hw hs hsr hrlt hA
    exact measure_mono_null hsub
      (by simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton (1 : ℝ≥0))
  have hconst : ∫ r in S, (∫ ω in A, β W s ω ∂P) ∂lebesgueNNReal =
      ((t : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := by
    rw [setIntegral_const, smul_eq_mul]
    congr 1
    rw [Measure.real_def, show S = Set.Ioc s t from rfl,
      Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub, ENNReal.coe_toReal,
      NNReal.coe_sub hst]
  calc
    ∫ ω in A, (∫ r in Set.Ioc s t, β W r ω ∂lebesgueNNReal) ∂P
        = ∫ r in S, ∫ ω in A, β W r ω ∂P ∂lebesgueNNReal := by
            simpa [S] using hswap
    _ = ∫ r in S, (∫ ω in A, β W s ω ∂P) ∂lebesgueNNReal := hcongr
    _ = ((t : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := hconst

private lemma stronglyMeasurable_integral_beta_joined (W : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (t : ℝ≥0) :
    StronglyMeasurable[joinedFiltration W hm t]
      (fun ω => ∫ r in Set.Ioc 0 t, β W r ω ∂lebesgueNNReal) := by
  let S : Set ℝ≥0 := Set.Ioc 0 t ∩ Set.Iio 1
  have hS : MeasurableSet S := measurableSet_Ioc.inter measurableSet_Iio
  have hSsub : S ⊆ Set.Ioc 0 t := Set.inter_subset_left
  have hEqω : ∀ ω, ∫ r in Set.Ioc 0 t, β W r ω ∂lebesgueNNReal =
      ∫ r in S, β W r ω ∂lebesgueNNReal := by
    intro ω
    have hfun : Set.EqOn (fun r => β W r ω) (S.indicator (fun r => β W r ω))
        (Set.Ioc 0 t) := by
      intro r hr
      rw [Set.indicator_apply]
      by_cases hrS : r ∈ S
      · simp [hrS]
      · have hrge : (1 : ℝ≥0) ≤ r := by
          exact le_of_not_gt (fun hlt => hrS ⟨hr, hlt⟩)
        have hr1 : ¬ r < 1 := not_lt.mpr hrge
        simp [hrS, β, hr1]
    rw [setIntegral_congr_fun measurableSet_Ioc hfun]
    rw [integral_indicator hS, Measure.restrict_restrict_of_subset hSsub]
  have hIocFin : (lebesgueNNReal.restrict (Set.Ioc 0 t)) S < ∞ := by
    rw [Measure.restrict_apply hS, Set.inter_eq_self_of_subset_left hSsub]
    refine (measure_mono hSsub (μ := lebesgueNNReal)).trans_lt ?_
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  let μS : Measure S := Measure.comap Subtype.val (lebesgueNNReal.restrict (Set.Ioc 0 t))
  have hFin : IsFiniteMeasure μS := by
    refine ⟨?_⟩
    change (Measure.comap Subtype.val
      (lebesgueNNReal.restrict (Set.Ioc 0 t))) Set.univ < ∞
    rw [comap_subtype_coe_apply hS, Set.image_univ, Subtype.range_coe]
    exact hIocFin
  let u : S → Ω → ℝ := fun r ω => β W r.1 ω
  have hcont_sub : ∀ ω, Continuous (fun r : S => u r ω) := by
    intro ω
    have hfun : (fun r : S => u r ω) =
        fun r : S => (W 1 ω - W r.1 ω) / (1 - (r.1 : ℝ)) := by
      funext r
      have hrlt : r.1 < (1 : ℝ≥0) := r.2.2
      simp [u, β, hrlt]
    rw [hfun]
    have hnum : Continuous fun r : S => W 1 ω - W r.1 ω :=
      continuous_const.sub ((hc ω).comp continuous_subtype_val)
    have hden : Continuous fun r : S => 1 - (r.1 : ℝ) :=
      continuous_const.sub (NNReal.continuous_coe.comp continuous_subtype_val)
    exact hnum.div hden fun r => by
      have hrlt : (r.1 : ℝ) < 1 := by exact_mod_cast r.2.2
      linarith
  have hmeas_u : ∀ r : S, StronglyMeasurable[joinedFiltration W hm t] (u r) := by
    intro r
    have hform : u r = fun ω => (W 1 ω - W r.1 ω) / (1 - (r.1 : ℝ)) := by
      funext ω
      have hrlt : r.1 < (1 : ℝ≥0) := r.2.2
      simp [u, β, hrlt]
    have hWr : Measurable[joinedFiltration W hm t] (W r.1) :=
      (measurable_W_joined W hm r.1).mono
        ((joinedFiltration W hm).mono r.2.1.2) le_rfl
    rw [hform]
    exact ((measurable_one_joined W hm t).sub hWr).div_const _ |>.stronglyMeasurable
  let _ : MeasurableSpace Ω := joinedFiltration W hm t
  have hjoint : StronglyMeasurable (Function.uncurry u) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont_sub hmeas_u
  have hInt : StronglyMeasurable fun ω : Ω =>
      ∫ r : S, Function.uncurry u (r, ω) ∂μS := by
    have hInt0 := hjoint.integral_prod_left' (μ := μS)
    simpa [Function.uncurry] using hInt0
  have hfun_eq : (fun ω : Ω => ∫ r : S, Function.uncurry u (r, ω) ∂μS) =
      fun ω : Ω => ∫ r in Set.Ioc 0 t, β W r ω ∂lebesgueNNReal := by
    funext ω
    rw [hEqω ω]
    rw [← Measure.restrict_restrict_of_subset hSsub]
    rw [← integral_subtype_comap hS (μ := lebesgueNNReal.restrict (Set.Ioc 0 t))
      (f := fun r : ℝ≥0 => β W r ω)]
    simp [μS, u]
  rw [hfun_eq] at hInt
  exact hInt

private noncomputable def driftIntegral (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Set.Ioc 0 t, β W r ω ∂lebesgueNNReal

private noncomputable def M (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W t ω - driftIntegral W t ω

private lemma integrable_driftIntegral (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) (t : ℝ≥0) :
    Integrable (driftIntegral W t) P :=
  integrable_beta_integral W hm hc hw t

private lemma integrable_M (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) (t : ℝ≥0) :
    Integrable (M W t) P :=
  (integrable_W W hw t).sub (integrable_driftIntegral W hm hc hw t)

private lemma stronglyAdapted_M (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) :
    StronglyAdapted (joinedFiltration W hm) (M W) := by
  intro t
  exact ((measurable_W_joined W hm t).sub
    (stronglyMeasurable_integral_beta_joined W hm hc t).measurable).stronglyMeasurable

private lemma beta_integral_split_ae (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, driftIntegral W t ω - driftIntegral W s ω =
      ∫ r in Set.Ioc s t, β W r ω ∂lebesgueNNReal := by
  filter_upwards [integrable_beta_ae_paths W hm hc hw] with ω hω
  have hsplit : Set.Ioc (0 : ℝ≥0) t = Set.Ioc 0 s ∪ Set.Ioc s t :=
    (Set.Ioc_union_Ioc_eq_Ioc zero_le hst).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) := by
    rw [Set.Ioc_disjoint_Ioc]
    simp
  have hsum := setIntegral_union (f := fun r => β W r ω) hdisj measurableSet_Ioc
    (hω.integrableOn) (hω.integrableOn)
  rw [← hsplit] at hsum
  unfold driftIntegral
  linarith

private lemma integral_beta_Ioc_eq_zero (W : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hs : 1 ≤ s) (ω : Ω) :
    ∫ r in Set.Ioc s t, β W r ω ∂lebesgueNNReal = 0 := by
  have hfun : Set.EqOn (fun r => β W r ω) (fun _ => 0) (Set.Ioc s t) := by
    intro r hr
    have hr1 : (1 : ℝ≥0) < r := lt_of_le_of_lt hs hr.1
    have hnot : ¬ r < 1 := not_lt.mpr hr1.le
    simp [β, hnot]
  rw [setIntegral_congr_fun measurableSet_Ioc hfun, integral_zero]

private lemma setIntegral_increment_eq_zero (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hw : IsBrownianReal W P) {s u t : ℝ≥0} (hsu : s ≤ u) (h1u : 1 ≤ u) (hut : u ≤ t)
    {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, (W t ω - W u ω) ∂P = 0 := by
  have hInd : IndepFun (fun ω => W t ω - W u ω)
      (fun ω v => pastCoord W s v ω) P :=
    indep_increment_past W hw hsu h1u hut
  have hZ : AEMeasurable (fun ω => W t ω - W u ω) P :=
    (hw.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_fun_sub).aemeasurable
  have hzero : ∫ ω, (W t ω - W u ω) ∂P = 0 := by
    have hsub : ∫ ω, (W t - W u) ω ∂P =
        (∫ ω, W t ω ∂P) - ∫ ω, W u ω ∂P :=
      integral_sub (integrable_W W hw t) (integrable_W W hw u)
    change ∫ ω, (W t - W u) ω ∂P = 0
    rw [hsub, hw.toIsPreBrownianReal.integral_eval t,
      hw.toIsPreBrownianReal.integral_eval u]
    ring
  exact setIntegral_eq_zero_of_indep_past W hm hZ hzero hInd hA

private lemma setIntegral_M_sub_eq_zero_of_le_one (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hs : s < 1) (hst : s ≤ t) (ht : t ≤ 1)
    {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, (M W t ω - M W s ω) ∂P = 0 := by
  have hAm : MeasurableSet A := (joinedFiltration W hm).le s A hA
  let g : Ω → ℝ := fun ω => ∫ r in Set.Ioc s t, β W r ω ∂lebesgueNNReal
  have hdrift_ae : (fun ω => driftIntegral W t ω - driftIntegral W s ω) =ᵐ[P] g :=
    beta_integral_split_ae W hm hc hw hst
  have hMae : (fun ω => M W t ω - M W s ω) =ᵐ[P]
      fun ω => (W t ω - W s ω) - g ω := by
    filter_upwards [hdrift_ae] with ω hω
    unfold M
    linarith
  have hDriftInt : Integrable (driftIntegral W t) P :=
    integrable_driftIntegral W hm hc hw t
  have hDriftS : Integrable (driftIntegral W s) P :=
    integrable_driftIntegral W hm hc hw s
  have hgint : Integrable g P := by
    have hsub : Integrable (fun ω => driftIntegral W t ω - driftIntegral W s ω) P :=
      hDriftInt.sub hDriftS
    exact hsub.congr (by filter_upwards [hdrift_ae] with ω hω; exact hω)
  have hWint : Integrable (fun ω => W t ω - W s ω) P :=
    (integrable_W W hw t).sub (integrable_W W hw s)
  rw [setIntegral_congr_ae hAm (by filter_upwards [hMae] with ω hω _; exact hω)]
  change ∫ ω in A, ((fun ω => W t ω - W s ω) - g) ω ∂P = 0
  have hlin : ∫ ω in A, ((fun ω => W t ω - W s ω) - g) ω ∂P =
      (∫ ω in A, (W t ω - W s ω) ∂P) - ∫ ω in A, g ω ∂P := by
    simpa only [Pi.sub_apply] using integral_sub (μ := P.restrict A)
      (f := fun ω => W t ω - W s ω) (g := g)
      hWint.integrableOn hgint.integrableOn
  rw [hlin]
  have hWset := setIntegral_W_sub_eq_beta W hm hw hs hst ht hA
  have hIntSet := setIntegral_integral_beta W hm hc hw hs hst ht hA
  have hIntSet' : ∫ ω in A, g ω ∂P =
      ((t : ℝ) - (s : ℝ)) * ∫ ω in A, β W s ω ∂P := by
    simpa [g] using hIntSet
  rw [hWset, hIntSet']
  ring

private lemma setIntegral_M_eq_M_one_of_crossing (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hs1 : s ≤ 1) (ht1 : 1 ≤ t)
    {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, (M W t ω - M W 1 ω) ∂P = 0 := by
  have hdrift_ae := beta_integral_split_ae W hm hc hw ht1
  have hMae : (fun ω => M W t ω - M W 1 ω) =ᵐ[P] fun ω => W t ω - W 1 ω := by
    filter_upwards [hdrift_ae] with ω hω
    have hzero := integral_beta_Ioc_eq_zero W (t := t) (le_rfl : (1 : ℝ≥0) ≤ 1) ω
    unfold M
    linarith
  rw [setIntegral_congr_ae ((joinedFiltration W hm).le s A hA)
    (by filter_upwards [hMae] with ω hω _; exact hω)]
  exact setIntegral_increment_eq_zero W hm hw hs1 le_rfl ht1 hA

private lemma setIntegral_M_sub_eq_zero (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, (M W t ω - M W s ω) ∂P = 0 := by
  by_cases hs : s < 1
  · by_cases ht : t ≤ 1
    · exact setIntegral_M_sub_eq_zero_of_le_one W hm hc hw hs hst ht hA
    · have ht1 : 1 ≤ t := (not_le.mp ht).le
      have hs1 : s ≤ 1 := le_of_lt hs
      have h1 : ∫ ω in A, (M W 1 ω - M W s ω) ∂P = 0 :=
        setIntegral_M_sub_eq_zero_of_le_one W hm hc hw hs hs1 le_rfl hA
      have h2 : ∫ ω in A, (M W t ω - M W 1 ω) ∂P = 0 :=
        setIntegral_M_eq_M_one_of_crossing W hm hc hw hs1 ht1 hA
      have hlin : ∫ ω in A, (M W t ω - M W s ω) ∂P =
          ∫ ω in A, (M W 1 ω - M W s ω) ∂P +
            ∫ ω in A, (M W t ω - M W 1 ω) ∂P := by
        have h1int := integrable_M W hm hc hw 1
        have h2int := integrable_M W hm hc hw s
        have h3int := integrable_M W hm hc hw t
        calc
          ∫ ω in A, (M W t ω - M W s ω) ∂P
              = ∫ ω in A,
                  ((M W 1 ω - M W s ω) + (M W t ω - M W 1 ω)) ∂P := by
                  congr 1
                  funext ω
                  ring
          _ = ∫ ω in A, (M W 1 ω - M W s ω) ∂P +
                ∫ ω in A, (M W t ω - M W 1 ω) ∂P := by
                  have hadd := integral_add (μ := P.restrict A)
                    (f := fun ω => M W 1 ω - M W s ω)
                    (g := fun ω => M W t ω - M W 1 ω)
                    ((h1int.sub h2int).integrableOn)
                    ((h3int.sub h1int).integrableOn)
                  simpa only [Pi.add_apply] using hadd
      rw [hlin, h1, h2, add_zero]
  · have hs1 : 1 ≤ s := le_of_not_gt hs
    have hdrift_ae := beta_integral_split_ae W hm hc hw hst
    have hMae : (fun ω => M W t ω - M W s ω) =ᵐ[P] fun ω => W t ω - W s ω := by
      filter_upwards [hdrift_ae] with ω hω
      have hzero := integral_beta_Ioc_eq_zero W (t := t) hs1 ω
      unfold M
      linarith
    rw [setIntegral_congr_ae ((joinedFiltration W hm).le s A hA)
      (by filter_upwards [hMae] with ω hω _; exact hω)]
    exact setIntegral_increment_eq_zero W hm hw le_rfl hs1 hst hA

private lemma setIntegral_M_eq (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[joinedFiltration W hm s] A) :
    ∫ ω in A, M W t ω ∂P = ∫ ω in A, M W s ω ∂P := by
  have hMt := integrable_M W hm hc hw t
  have hMs := integrable_M W hm hc hw s
  have hsub : ∫ ω in A, (M W t ω - M W s ω) ∂P =
      ∫ ω in A, M W t ω ∂P - ∫ ω in A, M W s ω ∂P := by
    simpa only [Pi.sub_apply] using integral_sub (μ := P.restrict A)
      (f := M W t) (g := M W s) hMt.integrableOn hMs.integrableOn
  have hzero := setIntegral_M_sub_eq_zero W hm hc hw hst hA
  rw [hsub] at hzero
  linarith

private lemma martingale_M (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) :
    Martingale (M W) (joinedFiltration W hm) P := by
  refine ⟨stronglyAdapted_M W hm hc, fun s t hst => ?_⟩
  have h := ae_eq_condExp_of_forall_setIntegral_eq (μ := P)
    (m := joinedFiltration W hm s) (m₀ := m) ((joinedFiltration W hm).le s)
    (f := M W t) (g := M W s) (integrable_M W hm hc hw t)
    (fun A hA _ => (integrable_M W hm hc hw s).integrableOn)
    (fun A hA _ => (setIntegral_M_eq W hm hc hw hst hA).symm)
    ((stronglyAdapted_M W hm hc s).aestronglyMeasurable)
  exact h.symm

/-- The Brownian motion `W` can be written as a martingale plus its bridge drift relative to the
natural filtration enlarged from time `0` by the endpoint `W 1`. -/
theorem raw (W : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hw : IsBrownianReal W P) :
    ∃ 𝓗 : Filtration ℝ≥0 m, Adapted 𝓗 W ∧ Measurable[𝓗 0] (W 1) ∧
      (∀ᵐ ω ∂P, Integrable (fun s ↦ β W s ω) lebesgueNNReal) ∧
      Martingale (fun t ω ↦ W t ω - ∫ r in Set.Ioc 0 t, β W r ω ∂lebesgueNNReal) 𝓗 P := by
  refine ⟨joinedFiltration W hm, ?_, ?_, integrable_beta_ae_paths W hm hc hw, ?_⟩
  · intro t
    exact measurable_W_joined W hm t
  · exact measurable_one_joined W hm 0
  · change Martingale (M W) (joinedFiltration W hm) P
    exact martingale_M W hm hc hw

end Kallenberg.Internal.StochasticGeometry.BridgeRegression
