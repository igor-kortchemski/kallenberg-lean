/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.LocalTimeComparison
public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator
public import Kallenberg.Internal.LocalTime.SemimartingaleIntegrands
public import Kallenberg.LocalTime.ItoTanaka
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure

/-! # Pathwise uniqueness for a measurable drift and a diffusion coefficient without zeros

Used for the statements of `Kallenberg.StochasticEquations.PathwiseComparison`.

If `σ` satisfies the condition on its modulus of continuity, the maximum of two solutions `x` and
`y` of the real equation `(σ, b)`, for the same Brownian motion, is again a solution, by Tanaka's
formula, since `y - x` has local time `0` at the level `0`. If moreover `σ` has no zero, the scale
function `p`, with `p'' = -2 b p' / σ²`, turns every solution into a continuous local martingale. So
`p(x ∨ y) - p(x)` is a nonnegative continuous local martingale starting at `0`, hence it is `0`, and
`y ≤ x`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open Kallenberg.Internal.LocalTime (measurable_real_leftSign abs_real_leftSign)
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

/-! ### The scale function -/

section Scale

/-- For a locally integrable function `u`, there is a function `p` of class `C¹` with `p' > 0`, such
that `p'` is locally absolutely continuous with the density `-u p'`: namely
`p(x) = ∫_0^x exp(-∫_0^v u) dv`. -/
theorem exists_scaleFunction {u : ℝ → ℝ} (hu : LocallyIntegrable u) :
    ∃ p : ℝ → ℝ, ContDiff ℝ 1 p ∧ (∀ x, 0 < deriv p x) ∧ LocallyIntegrable (fun x ↦ -(u x * deriv p x)) ∧
      ∀ a b : ℝ, deriv p b - deriv p a = ∫ x in a..b, -(u x * deriv p x) := by
  have hui (a b : ℝ) : IntervalIntegrable u volume a b := (hu.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  let U : ℝ → ℝ := fun v ↦ ∫ x in (0 : ℝ)..v, u x
  have hUc : Continuous U := intervalIntegral.continuous_primitive hui 0
  let g : ℝ → ℝ := fun v ↦ Real.exp (-U v)
  have hgc : Continuous g := Real.continuous_exp.comp hUc.neg
  let p : ℝ → ℝ := fun x ↦ ∫ v in (0 : ℝ)..x, g v
  have hpd (x : ℝ) : HasDerivAt p (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _) (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hp : deriv p = g := funext fun x ↦ (hpd x).deriv
  refine ⟨p, contDiff_one_iff_deriv.2 ⟨fun x ↦ (hpd x).differentiableAt, hp ▸ hgc⟩, fun x ↦ hp ▸ Real.exp_pos _, ?_, fun a b ↦ ?_⟩
  · rw [hp]
    exact (hu.mul_continuous hgc).neg
  · rw [hp]
    -- `U` is absolutely continuous on an interval containing `0`, `a` and `b`
    have hUac : AbsolutelyContinuousOnInterval U a b := by
      have h0 : (0 : ℝ) ∈ Set.uIcc (min 0 (min a b)) (max 0 (max a b)) :=
        Set.mem_uIcc.2 (.inl ⟨min_le_left _ _, le_max_left _ _⟩)
      refine ((hui (min 0 (min a b)) (max 0 (max a b))).absolutelyContinuousOnInterval_intervalIntegral h0).mono ?_
      refine Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (.inl ⟨?_, ?_⟩)) (Set.mem_uIcc.2 (.inl ⟨?_, ?_⟩)) <;> simp
    have hgac : AbsolutelyContinuousOnInterval g a b := by
      obtain ⟨R, hR⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hUc.continuousOn
      have hexp : ContDiffOn ℝ 1 (fun y : ℝ ↦ Real.exp (-y)) (Set.Icc (-R) R) := (Real.contDiff_exp.comp contDiff_neg).contDiffOn
      obtain ⟨K, hK⟩ := hexp.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
      exact hK.comp_absolutelyContinuousOnInterval (fun x hx ↦ abs_le.1 (hR x hx)) hUac
    rw [← hgac.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hu] with x hx _
    have h : deriv g x = Real.exp (-U x) * -u x := ((hx 0).neg.exp).deriv
    change deriv g x = -(u x * Real.exp (-U x))
    rw [h]
    ring

end Scale

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {σ b : ℝ → ℝ} {X Y : Ω → C(ℝ≥0, Fin 1 → ℝ)}

/-! ### Pathwise integrals and progressive processes -/

/-- The coordinate of a random path is continuous in time. -/
private lemma continuous_coord (X : Ω → C(ℝ≥0, Fin 1 → ℝ)) (ω : Ω) : Continuous fun t ↦ X ω t 0 :=
  (continuous_apply 0).comp (X ω).continuous

/-- The product of a locally integrable function of time and a measurable function bounded on
compact intervals is locally integrable. -/
private lemma integrableOn_mul_of_bounded {v a : ℝ≥0 → ℝ} (hv : Measurable v) (hvb : ∀ t, ∃ C : ℝ, ∀ s ≤ t, |v s| ≤ C) {t : ℝ≥0}
    (ha : IntegrableOn a (Set.Ioc 0 t) lebesgueNNReal) : IntegrableOn (fun s ↦ v s * a s) (Set.Ioc 0 t) lebesgueNNReal := by
  obtain ⟨C, hC⟩ := hvb t
  exact Integrable.bdd_mul (c := C) ha hv.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hC s hs.2)

/-- A measurable function of a progressive real process is progressive. -/
private lemma isStronglyProgressive_comp {x : ℝ≥0 → Ω → ℝ} (hx : IsStronglyProgressive 𝓕 x) {f : ℝ → ℝ} (hf : Measurable f) :
    IsStronglyProgressive 𝓕 fun t ω ↦ f (x t ω) :=
  fun i ↦ (hf.comp (hx i).measurable).stronglyMeasurable

/-- The coordinate of an adapted random path is progressive. -/
private lemma isStronglyProgressive_coord (hX : Adapted 𝓕 fun t ω ↦ X ω t) : IsStronglyProgressive 𝓕 fun t ω ↦ X ω t 0 :=
  StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦ ((measurable_pi_apply 0).comp (hX t)).stronglyMeasurable)
    (continuous_coord X)

/-! ### The maximum of two solutions -/

/-- Associativity of the stochastic integral, for a bounded factor `U`: if `J = V · M`, then `U · J`
exists, and it is `(U V) · M`. -/
private lemma exists_isStochasticIntegral_mul [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M U V J : ℝ≥0 → Ω → ℝ}
    (hJ : IsStochasticIntegral 𝓕 P M V J) (hU : IsStronglyProgressive 𝓕 U) (hUb : ∀ t ω, |U t ω| ≤ 1)
    (hUV : IsMartingaleIntegrand 𝓕 P M fun t ω ↦ U t ω * V t ω) :
    ∃ K, IsStochasticIntegral 𝓕 P J U K ∧ IsStochasticIntegral 𝓕 P M (fun t ω ↦ U t ω * V t ω) K := by
  have hJm := hJ.isContinuousLocalMartingale
  have hUJ : IsMartingaleIntegrand 𝓕 P J U :=
    Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hJm hU (.of_forall fun ω _ ↦ ⟨1, fun s _ ↦ hUb s ω⟩)
  obtain ⟨K, hK, -⟩ := exists_isStochasticIntegral h𝓕 hJm hUJ
  refine ⟨K, hK, ?_⟩
  have hVs : IsSemimartingaleIntegrand 𝓕 P M V :=
    ⟨M, _, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hJ.integrator, hJ.integrand,
      Kallenberg.Internal.BrownianCalculus.isVariationIntegrand_zero_of_stronglyProgressive hJ.integrand.isStronglyProgressive⟩
  have hUs : IsSemimartingaleIntegrand 𝓕 P J U :=
    ⟨J, _, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hJm, hUJ,
      Kallenberg.Internal.BrownianCalculus.isVariationIntegrand_zero_of_stronglyProgressive hU⟩
  have hJs := ((isSemimartingaleIntegral_special_cases h𝓕).1 M hJ.integrator hJ.integrand).2 hJ
  have hKs := ((isSemimartingaleIntegral_special_cases h𝓕).1 J hJm hUJ).2 hK
  exact ((isSemimartingaleIntegral_special_cases h𝓕).1 M hJ.integrator hUV).1
    (((isSemimartingaleIntegral_chain_rule h𝓕 hU hVs hJs).2 hUs K).1 hKs)

/-- Step for [kallenberg2021], proof of Theorem 33.3: if `σ` satisfies the condition (9) on its
modulus of continuity, the maximum of two solutions of the real equation `(σ, b)`, for the same
filtration and the same Brownian motion, is a solution. -/
theorem isSDESolution_sup (hσ : HasDivergentModulus σ) (hb : Measurable b)
    (hX : IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B X) (hY : IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B Y) :
    IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B fun ω ↦ X ω ⊔ Y ω := by
  have hσm := HasDivergentModulus.measurable hσ
  have hσc := HasDivergentModulus.continuous hσ
  obtain ⟨hrc, h𝓕, hB, hAX, hiX, J₁, hJ₁, h₁⟩ := (isSDESolution_scalar_iff hσm hb).1 hX
  obtain ⟨-, -, -, hAY, hiY, J₂, hJ₂, h₂⟩ := (isSDESolution_scalar_iff hσm hb).1 hY
  have hbX := ae_integrableOn_of_isSDESolution hσm hb hX
  have hbY := ae_integrableOn_of_isSDESolution hσm hb hY
  obtain ⟨J, hJ, hdec, -⟩ := exists_decomposition_sub_of_isSDESolution hσm hb hb hX hY
  obtain ⟨L, hL⟩ := exists_isSemimartingaleLocalTimeField h𝓕 ⟨_, _, hdec⟩
  have hL0 := localTime_zero_eq_zero_of_isSDESolution_sub hσ hb hb hX hY hL
  obtain ⟨I, hI, hLI⟩ := hL.isSemimartingaleLocalTime 0
  have hpX := isStronglyProgressive_coord hAX
  have hpY := isStronglyProgressive_coord hAY
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.leftSign (Y ω t 0 - X ω t 0 - 0)
  have hS : IsStronglyProgressive 𝓕 S :=
    isStronglyProgressive_comp (f := fun x ↦ Real.leftSign (x - 0)) (hpY.sub hpX) (measurable_real_leftSign.comp (measurable_id.sub_const 0))
  have hSb (t : ℝ≥0) (ω : Ω) : |S t ω| ≤ 1 := (abs_real_leftSign _).le
  have hSb' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |S s ω| ≤ C := .of_forall fun ω _ ↦ ⟨1, fun s _ ↦ hSb s ω⟩
  have hSm (ω : Ω) : Measurable fun t ↦ S t ω :=
    (measurable_real_leftSign.comp (measurable_id.sub_const 0)).comp ((continuous_coord Y ω).sub (continuous_coord X ω)).measurable
  -- the martingale part of the integral of the sign
  have hUV : IsMartingaleIntegrand 𝓕 P (fun t ω ↦ B ω t 0) fun t ω ↦ S t ω * (σ (Y ω t 0) - σ (X ω t 0)) := by
    refine Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hJ.integrator
      (hS.mul hJ.integrand.isStronglyProgressive) (.of_forall fun ω t ↦ ?_)
    obtain ⟨C, hC⟩ := Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous
      ((hσc.comp (continuous_coord Y ω)).sub (hσc.comp (continuous_coord X ω))) t
    refine ⟨C, fun s hs ↦ ?_⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hSb s ω)).trans (hC s hs)
  obtain ⟨K, hKJ, hK⟩ := exists_isStochasticIntegral_mul h𝓕 hJ hS hSb hUV
  have hξ : Measurable[𝓕 0] fun ω ↦ Y ω 0 0 - X ω 0 0 :=
    ((measurable_pi_apply 0).comp (hAY 0)).sub ((measurable_pi_apply 0).comp (hAX 0))
  have hKM : IsStochasticIntegral 𝓕 P (fun t ω ↦ J t ω + (Y ω 0 0 - X ω 0 0)) S K := by
    have h := isStochasticIntegral_linear_integrator h𝓕 hKJ
      (Kallenberg.Internal.LocalTime.isStochasticIntegral_const_of_measurable h𝓕 hξ hS hSb') 1 1
    simpa only [one_mul, mul_zero, add_zero] using h
  have hV := Kallenberg.Internal.StochasticCalculus.isVariationIntegrand_of_bounded hdec.continuous_variation hdec.hasLocallyFiniteVariation hS hSb'
  have hIeq := isSemimartingaleIntegral_unique h𝓕 hI (isSemimartingaleIntegral_iff h𝓕 hdec hKM hV).1
  refine (isSDESolution_scalar_iff hσm hb).2 ⟨hrc, h𝓕, hB, fun t ↦ ?_, ?_, fun t ω ↦ 1 / 2 * (J₁ t ω + J₂ t ω) + 1 / 2 * K t ω, ?_, ?_⟩
  · exact (hAX t).sup (hAY t)
  · filter_upwards [hiX, hiY] with ω h1 h2 t
    have hm : Measurable fun s ↦ ‖σ (X ω s 0)‖ₑ ^ 2 + ‖b (X ω s 0)‖ₑ :=
      ((hσm.comp (continuous_coord X ω).measurable).enorm.pow_const 2).add (hb.comp (continuous_coord X ω).measurable).enorm
    refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) ((lintegral_add_left hm _).trans_lt (ENNReal.add_lt_top.2 ⟨h1 t, h2 t⟩))
    change ‖σ (X ω s 0 ⊔ Y ω s 0)‖ₑ ^ 2 + ‖b (X ω s 0 ⊔ Y ω s 0)‖ₑ ≤ _
    rcases le_total (X ω s 0) (Y ω s 0) with h | h
    · rw [sup_eq_right.2 h]
      exact le_add_self
    · rw [sup_eq_left.2 h]
      exact le_self_add
  · have h := isStochasticIntegral_linear_integrand h𝓕 (isStochasticIntegral_linear_integrand h𝓕 hJ₁ hJ₂ 1 1) hK (1 / 2) (1 / 2)
    simp only [one_mul] at h
    convert h using 1
    funext t ω
    change σ (X ω t 0 ⊔ Y ω t 0) = _
    by_cases hs : 0 < Y ω t 0 - X ω t 0
    · rw [sup_eq_right.2 (sub_pos.1 hs).le]
      simp only [S, Real.leftSign, sub_zero, hs, ite_true]
      ring
    · rw [sup_eq_left.2 (sub_nonpos.1 (not_lt.1 hs))]
      simp only [S, Real.leftSign, sub_zero, hs, ite_false]
      ring
  · filter_upwards [hbX, hbY, h₁, h₂, hL0, hLI, hIeq] with ω h1 h2 h3 h4 h5 h6 h7 t
    have hβ (t : ℝ≥0) : IntegrableOn (fun s ↦ b (Y ω s 0) - b (X ω s 0)) (Set.Ioc 0 t) lebesgueNNReal := (h2 t).2.sub (h1 t).2
    have hSβ : IntegrableOn (fun s ↦ S s ω * (b (Y ω s 0) - b (X ω s 0))) (Set.Ioc 0 t) lebesgueNNReal :=
      integrableOn_mul_of_bounded (hSm ω) (fun _ ↦ ⟨1, fun s _ ↦ hSb s ω⟩) (hβ t)
    have hXY : IntegrableOn (fun s ↦ b (X ω s 0) + b (Y ω s 0)) (Set.Ioc 0 t) lebesgueNNReal := (h1 t).2.add (h2 t).2
    have hfv := Kallenberg.Internal.BrownianCalculus.pathIntegral_density hβ hSβ
    have hdrift : ∫ s in Set.Ioc 0 t, b (X ω s 0 ⊔ Y ω s 0) ∂lebesgueNNReal =
        1 / 2 * (∫ s in Set.Ioc 0 t, b (X ω s 0) ∂lebesgueNNReal + ∫ s in Set.Ioc 0 t, b (Y ω s 0) ∂lebesgueNNReal +
          ∫ s in Set.Ioc 0 t, S s ω * (b (Y ω s 0) - b (X ω s 0)) ∂lebesgueNNReal) := by
      rw [← integral_add (h1 t).2 (h2 t).2, ← integral_add hXY hSβ, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      by_cases hs : 0 < Y ω s 0 - X ω s 0
      · simp only [S, Real.leftSign, sub_zero, hs, ite_true, sup_eq_right.2 (sub_pos.1 hs).le]
        ring
      · simp only [S, Real.leftSign, sub_zero, hs, ite_false, sup_eq_left.2 (sub_nonpos.1 (not_lt.1 hs))]
        ring
    have hmax (x y : ℝ) : x ⊔ y = 1 / 2 * (x + y + |y - x|) := by
      rcases le_total x y with h | h
      · rw [sup_eq_right.2 h, abs_of_nonneg (sub_nonneg.2 h)]
        ring
      · rw [sup_eq_left.2 h, abs_of_nonpos (sub_nonpos.2 h)]
        ring
    have h8 := h6 t
    have h9 := h7 t
    have h10 := h3 t
    have h11 := h4 t
    rw [h5 t] at h8
    simp only [finiteVariationIntegral, sub_zero] at h8 h9
    rw [hfv] at h9
    change X ω t 0 ⊔ Y ω t 0 = X ω 0 0 ⊔ Y ω 0 0 + _ + ∫ s in Set.Ioc 0 t, b (X ω s 0 ⊔ Y ω s 0) ∂lebesgueNNReal
    rw [hdrift, hmax, hmax]
    linarith

/-! ### The scale function of a solution -/

/-- A solution `x` of the real equation `(σ, b)` is a continuous semi-martingale with the canonical
decomposition `x = (x_0 + ∫ σ(x) dβ) + ∫ b(x) ds`, and `[x] = ∫ σ(x)² ds`. -/
theorem exists_decomposition_of_isSDESolution (hσ : Measurable σ) (hb : Measurable b)
    (hX : IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B X) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun t ω ↦ σ (X ω t 0)) J ∧
      IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X ω t 0) (fun t ω ↦ J t ω + X ω 0 0)
        (fun t ω ↦ ∫ s in Set.Ioc 0 t, b (X ω s 0) ∂lebesgueNNReal) ∧
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X ω t 0) (fun t ω ↦ X ω t 0)
        fun t ω ↦ ∫ s in Set.Ioc 0 t, σ (X ω s 0) ^ 2 ∂lebesgueNNReal := by
  obtain ⟨hrc, h𝓕, hB, hA, -, J, hJ, h⟩ := (isSDESolution_scalar_iff hσ hb).1 hX
  have hi := ae_integrableOn_of_isSDESolution hσ hb hX
  have hx (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ X ω t 0 := (measurable_pi_apply 0).comp (hA t)
  have hβ : IsCovariation 𝓕 P (fun t ω ↦ B ω t 0) (fun t ω ↦ B ω t 0) fun t _ ↦ (t : ℝ) := by
    simpa using (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB).2 0 0
  have hreg {v : ℝ≥0 → ℝ} (hv : ∀ t, IntegrableOn v (Set.Ioc 0 t) lebesgueNNReal) :
      (Continuous fun t ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal) ∧
        LocallyBoundedVariationOn (fun t ↦ ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal) Set.univ := by
    have hv' : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure (fun s : ℝ≥0 ↦ (s : ℝ))) := by
      simpa only [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] using hv
    rw [Kallenberg.Internal.BrownianCalculus.setIntegral_eq_pathIntegral]
    exact ⟨Kallenberg.Internal.StochasticCalculus.continuous_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
        NNReal.continuous_coe hv',
      Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe
        NNReal.continuous_coe.isRightContinuous hv'⟩
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X ω t 0) (fun t ω ↦ J t ω + X ω 0 0)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, b (X ω s 0) ∂lebesgueNNReal) := by
    refine ⟨hx, Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hJ.isContinuousLocalMartingale (isCovariation_const (hx 0)).1,
      adapted_integral_comp hA (V := fun t x ↦ b (x t 0))
        ((isProgressiveFunctional_scalarDrift hb).apply (f := fun y : Fin 1 → ℝ ↦ y 0) (continuous_apply 0)),
      hi.mono fun ω hω ↦ (hreg fun t ↦ (hω t).2).1, .of_forall fun ω ↦ by simp, hi.mono fun ω hω ↦ (hreg fun t ↦ (hω t).2).2, ?_⟩
    filter_upwards [h] with ω h1 t
    rw [h1 t]
    ring
  refine ⟨J, hJ, hdec, _, _, _, _, hdec, hdec, ?_⟩
  refine Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial h𝓕 hJ.isContinuousLocalMartingale hJ.isContinuousLocalMartingale ?_ (hx 0) (hx 0)
  have h := isCovariation_isStochasticIntegral h𝓕 hJ hJ hβ
  convert h using 1
  funext t ω
  rw [Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral]
  simp only [sq]

/-- Let `p` be a function of class `C¹` whose derivative is locally absolutely continuous with the
density `q`, where `q σ² / 2 + b p' = 0` everywhere. Then `p(x)` is a continuous local martingale,
for every solution `x` of the real equation `(σ, b)`. -/
theorem isContinuousLocalMartingale_scaleFunction_comp (hσ : Measurable σ) (hb : Measurable b)
    (hX : IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B X) {p q : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (hq : LocallyIntegrable q)
    (hpq : ∀ a b : ℝ, deriv p b - deriv p a = ∫ x in a..b, q x) (hgen : ∀ x, q x * σ x ^ 2 = -(2 * (deriv p x * b x))) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ p (X ω t 0) := by
  obtain ⟨hrc, h𝓕, -, hA, -⟩ := (isSDESolution_scalar_iff hσ hb).1 hX
  have hi := ae_integrableOn_of_isSDESolution hσ hb hX
  obtain ⟨J, -, hdec, hQ⟩ := exists_decomposition_of_isSDESolution hσ hb hX
  have hpc : Continuous (deriv p) := (contDiff_one_iff_deriv.1 hp).2
  have hVc (ω : Ω) : Continuous fun t ↦ deriv p (X ω t 0) := hpc.comp (continuous_coord X ω)
  have hV : IsStronglyProgressive 𝓕 fun t ω ↦ deriv p (X ω t 0) := isStronglyProgressive_comp (isStronglyProgressive_coord hA) hpc.measurable
  have hVb (ω : Ω) (t : ℝ≥0) := Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous (hVc ω) t
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hdec.isContinuousLocalMartingale
    (Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hdec.isContinuousLocalMartingale hV (.of_forall hVb))
  have hIX := (isSemimartingaleIntegral_iff h𝓕 hdec hI (Kallenberg.Internal.StochasticCalculus.isVariationIntegrand_of_bounded
    hdec.continuous_variation hdec.hasLocallyFiniteVariation hV (.of_forall hVb))).1
  have hito := ito_formula_of_absolutelyContinuous_deriv h𝓕 hp hq hpq hIX hQ
  have hx0 : Measurable[𝓕 0] fun ω ↦ p (X ω 0 0) := hp.continuous.measurable.comp ((measurable_pi_apply 0).comp (hA 0))
  refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕
    (Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hI.isContinuousLocalMartingale (isCovariation_const hx0).1) ?_
  filter_upwards [hito, hi] with ω h1 h2 t
  have hbi : IntegrableOn (fun s ↦ deriv p (X ω s 0) * b (X ω s 0)) (Set.Ioc 0 t) lebesgueNNReal :=
    integrableOn_mul_of_bounded (hVc ω).measurable (hVb ω) (h2 t).2
  have hqe : (fun s ↦ q (X ω s 0) * σ (X ω s 0) ^ 2) = fun s ↦ -(2 * (deriv p (X ω s 0) * b (X ω s 0))) := funext fun s ↦ hgen _
  have hqi : IntegrableOn (fun s ↦ q (X ω s 0) * σ (X ω s 0) ^ 2) (Set.Ioc 0 t) lebesgueNNReal := by
    rw [hqe]
    exact (hbi.const_mul 2).neg
  have h3 := h1 t
  simp only [finiteVariationIntegral] at h3
  rw [Kallenberg.Internal.BrownianCalculus.pathIntegral_density (fun t ↦ (h2 t).2) hbi,
    Kallenberg.Internal.BrownianCalculus.pathIntegral_density (fun t ↦ (h2 t).1) hqi, hqe, integral_neg, integral_const_mul] at h3
  change I t ω + p (X ω 0 0) = p (X ω t 0)
  linarith

/-- Step for [kallenberg2021], proof of Theorem 33.3: let `σ` satisfy the condition (9) on its
modulus of continuity and have no zero, and let `2 b / σ²` be locally integrable. If `x` and `y`
solve the real equation `(σ, b)` for the same filtration and the same Brownian motion, and
`y_0 ≤ x_0` almost surely, then almost surely `y ≤ x` at all times. -/
theorem ae_forall_le_of_ne_zero (hσ : HasDivergentModulus σ) (hb : Measurable b) (hσ0 : ∀ x, σ x ≠ 0)
    (hu : LocallyIntegrable fun x ↦ 2 * b x / σ x ^ 2) (hX : IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B X)
    (hY : IsSDESolution (scalarDiffusion σ) (scalarDrift b) 𝓕 P B Y) (h0 : ∀ᵐ ω ∂P, Y ω 0 0 ≤ X ω 0 0) :
    ∀ᵐ ω ∂P, ∀ t, Y ω t 0 ≤ X ω t 0 := by
  have hσm := HasDivergentModulus.measurable hσ
  obtain ⟨hrc, h𝓕, -⟩ := (isSDESolution_scalar_iff hσm hb).1 hX
  obtain ⟨p, hp, hp0, hq, hpq⟩ := exists_scaleFunction hu
  have hmono : StrictMono p := strictMono_of_deriv_pos hp0
  have hgen (x : ℝ) : -(2 * b x / σ x ^ 2 * deriv p x) * σ x ^ 2 = -(2 * (deriv p x * b x)) := by
    have := hσ0 x
    field_simp
  have hN := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub h𝓕
    (isContinuousLocalMartingale_scaleFunction_comp hσm hb (isSDESolution_sup hσ hb hX hY) hp hq hpq hgen)
    (isContinuousLocalMartingale_scaleFunction_comp hσm hb hX hp hq hpq hgen)
  have hzero := ae_forall_eq_zero_of_le_add_mul_integral h𝓕 le_rfl hN.stronglyAdapted
    (fun ω ↦ (hp.continuous.comp (continuous_coord (fun ω ↦ X ω ⊔ Y ω) ω)).sub (hp.continuous.comp (continuous_coord X ω)))
    (fun t ω ↦ sub_nonneg.2 (hmono.monotone (le_sup_left : X ω t 0 ≤ X ω t 0 ⊔ Y ω t 0))) hN
    (h0.mono fun ω hω ↦ by
      change p (X ω 0 0 ⊔ Y ω 0 0) - p (X ω 0 0) = 0
      rw [sup_eq_left.2 hω, sub_self])
    (.of_forall fun ω t ↦ by rw [zero_mul, add_zero])
  filter_upwards [hzero] with ω hω t
  exact sup_eq_left.1 (hmono.injective (sub_eq_zero.1 (hω t)))

end Scalar

/-! ### Pathwise uniqueness -/

/-- For a continuous function `σ` without zeros and a bounded measurable function `b`, the function
`2 b / σ²` is locally integrable. -/
theorem locallyIntegrable_two_mul_div_sq {σ b : ℝ → ℝ} (hσ : Continuous σ) (hσ0 : ∀ x, σ x ≠ 0) (hb : Measurable b) {K : ℝ}
    (hK : ∀ x, |b x| ≤ K) : LocallyIntegrable fun x ↦ 2 * b x / σ x ^ 2 := by
  have h1 : LocallyIntegrable b :=
    (locallyIntegrable_const K).mono hb.aestronglyMeasurable (.of_forall fun x ↦ (hK x).trans (le_abs_self K))
  have h2 : Continuous fun x ↦ 2 / σ x ^ 2 := continuous_const.div (hσ.pow 2) fun x ↦ pow_ne_zero 2 (hσ0 x)
  refine (h1.mul_continuous h2).congr (.of_forall fun x ↦ ?_)
  ring

/-- [kallenberg2021], Theorem 33.3 (Skorohod, Yamada and Watanabe), second case: let `σ` and `b` be
bounded and measurable, let `σ` satisfy the condition (9) on its modulus of continuity, and
`σ(x) ≠ 0` for every `x`. Then pathwise uniqueness holds for the equation `(σ, b)` and every initial
law. The measurability of `σ` follows from (9). The book also assumes that `σ` is bounded; it is not
needed. -/
theorem pathwiseUniqueness_of_ne_zero {σ b : ℝ → ℝ} (hσ : HasDivergentModulus σ) (hb : Measurable b)
    (hbdd : ∃ K : ℝ, ∀ x, |b x| ≤ K) (hσ0 : ∀ x, σ x ≠ 0) (μ : Measure (Fin 1 → ℝ)) :
    PathwiseUniqueness (scalarDiffusion σ) (scalarDrift b) μ := by
  intro Ω m P 𝓕 B X Y hP hX hY h0 _
  obtain ⟨K, hK⟩ := hbdd
  have hu := locallyIntegrable_two_mul_div_sq (HasDivergentModulus.continuous hσ) hσ0 hb fun x ↦ hK x
  filter_upwards [ae_forall_le_of_ne_zero hσ hb hσ0 hu hX hY (h0.mono fun ω h ↦ (congrFun h 0).ge),
    ae_forall_le_of_ne_zero hσ hb hσ0 hu hY hX (h0.mono fun ω h ↦ (congrFun h 0).le)] with ω h1 h2
  ext t i
  rw [Subsingleton.elim i 0]
  exact le_antisymm (h2 t) (h1 t)

end Kallenberg.Internal.StochasticEquations
