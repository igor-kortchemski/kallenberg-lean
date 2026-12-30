/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.ClosedChain
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Auxiliary results: Density from the normalized gradient

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace GradientDensity

/-- Bound on a tail integral by the integral of the absolute value. -/
private lemma abs_tailIntegral_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ γ : Ω → ℝ} (hγint : Integrable γ P) (x : ℝ) :
    |∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P| ≤ ∫ ω, ‖γ ω‖ ∂P := by
  have h1 : ‖∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P‖ ≤
      ∫ ω in ξ ⁻¹' Set.Ioi x, ‖γ ω‖ ∂P :=
    norm_integral_le_integral_norm (fun ω ↦ γ ω)
  have h2 : ∫ ω in ξ ⁻¹' Set.Ioi x, ‖γ ω‖ ∂P ≤ ∫ ω, ‖γ ω‖ ∂P :=
    setIntegral_le_integral hγint.norm (Eventually.of_forall fun ω ↦ norm_nonneg (γ ω))
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h2

/-- Integration by parts against a continuous compactly supported test function. -/
private lemma integral_compactlySupported_eq {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ γ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hξm : Measurable ξ)
    (hU : ∀ᵐ ω ∂P, 0 < ‖U ω‖)
    (hγ : HasDivergence ζ P (fun ω ↦ (‖U ω‖ ^ 2)⁻¹ • U ω) γ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_comp : HasCompactSupport f) :
    ∫ x, f x ∂(P.map ξ) =
      ∫ x, f x * (∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P) ∂volume := by
  let F : ℝ → ℝ := fun t ↦ ∫ x in Set.Iio t, f x ∂volume
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_comp
  have hγ_int : Integrable γ P := hγ.2.1.1.integrable (by norm_num)
  have hF_eq : F = fun t ↦ ∫ x in Set.Iic (0 : ℝ), f x ∂volume +
      ∫ x in (0 : ℝ)..t, f x ∂volume := by
    funext t
    have hsub := intervalIntegral.integral_Iic_sub_Iic (f := f) (μ := volume)
      (a := (0 : ℝ)) (b := t) hf_int.integrableOn hf_int.integrableOn
    have hIic : ∫ x in Set.Iic t, f x ∂volume = ∫ x in Set.Iio t, f x ∂volume :=
      integral_Iic_eq_integral_Iio (f := f) (μ := volume) (x := t)
    change ∫ x in Set.Iio t, f x ∂volume = _
    rw [← hIic, ← hsub]
    ring
  have hF_deriv (t : ℝ) : HasDerivAt F (f t) t := by
    rw [hF_eq]
    have hiv : IntervalIntegrable f volume (0 : ℝ) t := hf_int.intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)
    have hderiv_iv : HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, f x ∂volume) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right hiv hmeas hf_cont.continuousAt
    exact hderiv_iv.const_add (∫ x in Set.Iic (0 : ℝ), f x ∂volume)
  have hderivF : deriv F = f := funext fun t ↦ (hF_deriv t).deriv
  have hF_contdiff : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t ↦ (hF_deriv t).differentiableAt, by rw [hderivF]; exact hf_cont⟩
  have hF_bound : ∃ C : ℝ, ∀ x, |deriv F x| ≤ C := by
    obtain ⟨Bf, hBf⟩ := hf_comp.exists_bound_of_continuous hf_cont
    refine ⟨Bf, fun x ↦ ?_⟩
    rw [hderivF]
    simpa [Real.norm_eq_abs] using hBf x
  have hFX' : HasMalliavinDerivative ζ P 2 (F ∘ ξ)
      (fun w ↦ deriv F (ξ w) • U w) :=
    ClosedChain.unary hζ hζm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hF_contdiff hF_bound hξ
  have hFX : HasMalliavinDerivative ζ P 2 (F ∘ ξ) (fun w ↦ f (ξ w) • U w) := by
    simpa [Function.comp_apply, hderivF] using hFX'
  have hduality := hγ.2.2 (F ∘ ξ) (fun w ↦ f (ξ w) • U w) hFX
  have hinner (ω : Ω) (hω : 0 < ‖U ω‖) :
      inner ℝ (f (ξ ω) • U ω) ((‖U ω‖ ^ 2)⁻¹ • U ω) = f (ξ ω) := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hne : ‖U ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 hω.ne'
    rw [inv_mul_cancel₀ hne, mul_one]
  have hleft : ∫ ω, inner ℝ (f (ξ ω) • U ω) ((‖U ω‖ ^ 2)⁻¹ • U ω) ∂P =
      ∫ ω, f (ξ ω) ∂P :=
    integral_congr_ae (hU.mono fun ω hω ↦ hinner ω hω)
  have hIP : ∫ ω, f (ξ ω) ∂P = ∫ ω, F (ξ ω) * γ ω ∂P := by
    calc ∫ ω, f (ξ ω) ∂P
        = ∫ ω, inner ℝ (f (ξ ω) • U ω) ((‖U ω‖ ^ 2)⁻¹ • U ω) ∂P := hleft.symm
      _ = ∫ ω, F (ξ ω) * γ ω ∂P := by
            simpa [Function.comp_apply] using hduality
  have hmap : ∫ x, f x ∂(P.map ξ) = ∫ ω, f (ξ ω) ∂P :=
    integral_map_of_stronglyMeasurable hξm hf_cont.stronglyMeasurable
  let K : ℝ → Ω → ℝ := fun x ω ↦ if x < ξ ω then f x * γ ω else 0
  have hK_int : Integrable (Function.uncurry K) (volume.prod P) := by
    have hprod : Integrable (fun p : ℝ × Ω ↦ f p.1 * γ p.2) (volume.prod P) :=
      hf_int.mul_prod hγ_int
    have hset : MeasurableSet {p : ℝ × Ω | p.1 < ξ p.2} :=
      measurableSet_lt measurable_fst (hξm.comp measurable_snd)
    refine hprod.mono ?_ ?_
    · have hfun : (Function.uncurry K) =
          {p : ℝ × Ω | p.1 < ξ p.2}.indicator (fun p ↦ f p.1 * γ p.2) := by
        funext p
        by_cases hp : p.1 < ξ p.2 <;> simp [Function.uncurry, K, Set.indicator, hp]
      rw [hfun]
      exact hprod.aestronglyMeasurable.indicator hset
    · filter_upwards with p
      by_cases hp : p.1 < ξ p.2
      · simp [Function.uncurry, K, hp]
      · simp [Function.uncurry, K, hp]
        positivity
  have hF_tail (ω : Ω) : F (ξ ω) * γ ω = ∫ x, K x ω ∂volume := by
    have hF_ind : F (ξ ω) = ∫ x, (Set.Iio (ξ ω)).indicator f x ∂volume := by
      change ∫ x in Set.Iio (ξ ω), f x ∂volume = _
      exact (integral_indicator measurableSet_Iio).symm
    rw [hF_ind, ← integral_mul_const (γ ω) (fun x ↦ (Set.Iio (ξ ω)).indicator f x)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases hx : x < ξ ω <;> simp [K, Set.indicator, hx])
  have hswap : ∫ ω, F (ξ ω) * γ ω ∂P =
      ∫ x, f x * (∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P) ∂volume := by
    calc ∫ ω, F (ξ ω) * γ ω ∂P
        = ∫ ω, ∫ x, K x ω ∂volume ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ hF_tail ω)
      _ = ∫ x, ∫ ω, K x ω ∂P ∂volume := (integral_integral_swap hK_int).symm
      _ = ∫ x, f x * (∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P) ∂volume := by
            apply integral_congr_ae
            apply Eventually.of_forall
            intro x
            dsimp only
            have hKx : (fun ω ↦ K x ω) =
                fun ω ↦ f x * (if x < ξ ω then γ ω else 0) := by
              funext ω
              by_cases hx : x < ξ ω <;> simp [K, hx]
            rw [hKx, integral_const_mul]
            congr 1
            have hind : (fun ω ↦ if x < ξ ω then γ ω else 0) =
                (ξ ⁻¹' Set.Ioi x).indicator γ := by
              funext ω
              simp [Set.indicator, Set.mem_preimage]
            rw [hind, integral_indicator (hξm measurableSet_Ioi)]
  calc ∫ x, f x ∂(P.map ξ)
      = ∫ ω, f (ξ ω) ∂P := hmap
    _ = ∫ ω, F (ξ ω) * γ ω ∂P := hIP
    _ = ∫ x, f x * (∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P) ∂volume := hswap

/-- The tent function at center `a` and scale `n`: height one at `a` and support of length
`2 / (n + 1)`. -/
private def tent (a : ℝ) (n : ℕ) : ℝ → ℝ :=
  fun t ↦ max 0 (1 - ((n : ℝ) + 1) * |t - a|)

private lemma continuous_tent (a : ℝ) (n : ℕ) : Continuous (tent a n) := by
  unfold tent
  fun_prop

private lemma tent_nonneg (a : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ tent a n t :=
  le_max_left _ _

private lemma tent_le_one (a : ℝ) (n : ℕ) (t : ℝ) : tent a n t ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ ((n : ℝ) + 1) * |t - a| :=
    mul_nonneg (by positivity) (abs_nonneg _)
  linarith

private lemma tent_self (a : ℝ) (n : ℕ) : tent a n a = 1 := by
  simp [tent]

private lemma hasCompactSupport_tent (a : ℝ) (n : ℕ) : HasCompactSupport (tent a n) := by
  refine HasCompactSupport.intro (isCompact_closedBall a (1 / ((n : ℝ) + 1))) ?_
  intro t ht
  have hpos : 0 < ((n : ℝ) + 1) := by positivity
  rw [Metric.mem_closedBall, Real.dist_eq, not_le] at ht
  have hmul : 1 < ((n : ℝ) + 1) * |t - a| := by
    have := (div_lt_iff₀ hpos).mp ht
    nlinarith
  unfold tent
  rw [max_eq_left]
  linarith

private lemma tent_eq_zero_of_not_mem_Icc {a : ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∉ Set.Icc (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1))) :
    tent a n t = 0 := by
  have habs : 1 / ((n : ℝ) + 1) ≤ |t - a| := by
    by_contra h
    have hlt : |t - a| < 1 / ((n : ℝ) + 1) := lt_of_not_ge h
    have h' := abs_lt.mp hlt
    exact ht ⟨by linarith [h'.1], by linarith [h'.2]⟩
  have hmul : 1 ≤ ((n : ℝ) + 1) * |t - a| := by
    have hpos : 0 < ((n : ℝ) + 1) := by positivity
    have := (div_le_iff₀ hpos).mp habs
    nlinarith
  unfold tent
  rw [max_eq_left]
  linarith

private lemma tendsto_tent (a t : ℝ) :
    Tendsto (fun n : ℕ ↦ tent a n t) atTop (𝓝 (if t = a then 1 else 0)) := by
  by_cases ht : t = a
  · subst t
    have hlim : Tendsto (fun n : ℕ ↦ tent a n a) atTop (𝓝 1) := by
      simp only [tent_self]
      exact tendsto_const_nhds
    simpa using hlim
  · have hpos : 0 < |t - a| := abs_pos.mpr (sub_ne_zero.mpr ht)
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / |t - a|)
    have hev : ∀ᶠ n : ℕ in atTop, tent a n t = 0 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 / |t - a| ≤ (n : ℝ) + 1 := by linarith
      have hmul : 1 ≤ ((n : ℝ) + 1) * |t - a| := by
        have := (div_le_iff₀ hpos).mp h1
        nlinarith
      unfold tent
      rw [max_eq_left]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ tent a n t) atTop (𝓝 0) :=
      Filter.Tendsto.congr' (hev.mono fun n hn ↦ hn.symm) tendsto_const_nhds
    simpa [ht] using hlim

private lemma volume_real_Icc_tent (a : ℝ) (n : ℕ) :
    volume.real (Set.Icc (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1))) =
      2 / ((n : ℝ) + 1) := by
  have hle : a - 1 / ((n : ℝ) + 1) ≤ a + 1 / ((n : ℝ) + 1) := by
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  rw [Real.volume_real_Icc_of_le hle]
  ring

private lemma volume_Icc_tent_lt_top (a : ℝ) (n : ℕ) :
    volume (Set.Icc (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1))) < ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- The law of `ξ` has no atoms. -/
private lemma no_atom {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ γ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hξm : Measurable ξ)
    (hU : ∀ᵐ ω ∂P, 0 < ‖U ω‖)
    (hγ : HasDivergence ζ P (fun ω ↦ (‖U ω‖ ^ 2)⁻¹ • U ω) γ) :
    ∀ a : ℝ, P (ξ ⁻¹' {a}) = 0 := by
  intro a
  let g : ℝ → ℝ := fun x ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P
  let C : ℝ := ∫ ω, ‖γ ω‖ ∂P
  have hγ_int : Integrable γ P := hγ.2.1.1.integrable (by norm_num)
  have hIP (n : ℕ) : ∫ x, tent a n x ∂(P.map ξ) =
      ∫ x, tent a n x * g x ∂volume :=
    integral_compactlySupported_eq hζ hζm hξ hξm hU hγ
      (continuous_tent a n) (hasCompactSupport_tent a n)
  have hLHS_lim : Tendsto (fun n : ℕ ↦ ∫ x, tent a n x ∂(P.map ξ)) atTop
      (𝓝 (P.real (ξ ⁻¹' {a}))) := by
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ ω, tent a n (ξ ω) ∂P) atTop
        (𝓝 (P.real (ξ ⁻¹' {a}))) := by
      have hconv : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ tent a n (ξ ω)) atTop
          (𝓝 ((ξ ⁻¹' {a}).indicator (1 : Ω → ℝ) ω)) := by
        filter_upwards with ω
        by_cases hω : ξ ω = a
        · have hval : (ξ ⁻¹' {a}).indicator (1 : Ω → ℝ) ω = 1 := by
            simp [Set.indicator, hω]
          rw [hval]
          simpa [hω] using tendsto_tent a (ξ ω)
        · have hval : (ξ ⁻¹' {a}).indicator (1 : Ω → ℝ) ω = 0 := by
            simp [Set.indicator, hω]
          rw [hval]
          simpa [hω] using tendsto_tent a (ξ ω)
      have hdom := tendsto_integral_of_dominated_convergence
        (μ := P) (F := fun n ω ↦ tent a n (ξ ω))
        (f := (ξ ⁻¹' {a}).indicator (1 : Ω → ℝ)) (bound := fun _ ↦ (1 : ℝ))
        (fun n ↦ by
          have hmeas : Measurable (fun ω : Ω ↦ tent a n (ξ ω)) :=
            (continuous_tent a n).measurable.comp hξm
          exact Measurable.aestronglyMeasurable hmeas)
        (integrable_const (1 : ℝ))
        (fun n ↦ by
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg a n (ξ ω))]
          exact tent_le_one a n (ξ ω))
        hconv
      simpa [integral_indicator_one (hξm (measurableSet_singleton a))] using hdom
    refine Filter.Tendsto.congr' (Eventually.of_forall fun n ↦ ?_) hlim_int
    exact (integral_map_of_stronglyMeasurable hξm
      (continuous_tent a n).stronglyMeasurable).symm
  have hRHS_lim : Tendsto (fun n : ℕ ↦ ∫ x, tent a n x * g x ∂volume) atTop (𝓝 0) := by
    have hbound (n : ℕ) :
        |∫ x, tent a n x * g x ∂volume| ≤ C * (2 / ((n : ℝ) + 1)) := by
      have hEq : ∫ x, tent a n x * g x ∂volume =
          ∫ x in Set.Icc (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1)),
            tent a n x * g x ∂volume := by
        symm
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        filter_upwards with x hx
        have hzero : tent a n x = 0 := tent_eq_zero_of_not_mem_Icc hx
        simp [hzero]
      have hC' : ∀ x ∈ Set.Icc (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1)),
          ‖tent a n x * g x‖ ≤ C := by
        intro x _
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hFabs : |tent a n x| ≤ 1 := by
          rw [abs_of_nonneg (tent_nonneg a n x)]
          exact tent_le_one a n x
        calc |tent a n x| * |g x| ≤ 1 * C :=
              mul_le_mul hFabs (abs_tailIntegral_le hγ_int x) (abs_nonneg _) zero_le_one
          _ = C := one_mul C
      have hb := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (f := fun x ↦ tent a n x * g x)
        (s := Set.Icc (a - 1 / ((n : ℝ) + 1)) (a + 1 / ((n : ℝ) + 1)))
        (C := C) (volume_Icc_tent_lt_top a n) hC'
      rw [← hEq] at hb
      rw [volume_real_Icc_tent] at hb
      simpa [Real.norm_eq_abs] using hb
    have hone : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have htwo : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hone.const_mul (2 : ℝ)
    have hlim : Tendsto (fun n : ℕ ↦ C * (2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using htwo.const_mul C
    have hnorm : Tendsto (fun n : ℕ ↦ ‖∫ x, tent a n x * g x ∂volume‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using hbound n) hlim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hRHS' : Tendsto (fun n : ℕ ↦ ∫ x, tent a n x ∂(P.map ξ)) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ ↦ ∫ x, tent a n x ∂(P.map ξ)) =
        fun n : ℕ ↦ ∫ x, tent a n x * g x ∂volume := by
      funext n
      exact hIP n
    rw [hfun]
    exact hRHS_lim
  have hreal0 : P.real (ξ ⁻¹' {a}) = 0 := tendsto_nhds_unique hLHS_lim hRHS'
  exact (measureReal_eq_zero_iff (measure_ne_top P (ξ ⁻¹' {a}))).mp hreal0

/-- Continuity of the tail integral `x ↦ ∫_{ξ > x} γ`. -/
private lemma continuous_g {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ γ : Ω → ℝ} (hξm : Measurable ξ) (hγ_int : Integrable γ P)
    (hnoatom : ∀ a : ℝ, P (ξ ⁻¹' {a}) = 0) :
    Continuous (fun x : ℝ ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let F : ℝ → Ω → ℝ := fun y ω ↦ if y < ξ ω then γ ω else 0
  have hF_eq (y : ℝ) : (∫ ω in ξ ⁻¹' Set.Ioi y, γ ω ∂P) = ∫ ω, F y ω ∂P := by
    have hind : F y = (ξ ⁻¹' Set.Ioi y).indicator γ := by
      funext ω
      simp [F, Set.indicator, Set.mem_preimage]
    rw [hind, integral_indicator (hξm measurableSet_Ioi)]
  have hlim : Tendsto (fun y : ℝ ↦ ∫ ω, F y ω ∂P) (𝓝 x) (𝓝 (∫ ω, F x ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝 x)
      (F := F) (f := F x) (bound := fun ω ↦ ‖γ ω‖) ?_ ?_ hγ_int.norm ?_
    · refine Eventually.of_forall fun y ↦ ?_
      have hfun : (fun ω : Ω ↦ if y < ξ ω then γ ω else 0) =
          (ξ ⁻¹' Set.Ioi y).indicator γ := by
        funext ω
        simp [Set.indicator, Set.mem_preimage]
      change AEStronglyMeasurable (fun ω : Ω ↦ if y < ξ ω then γ ω else 0) P
      rw [hfun]
      exact hγ_int.aestronglyMeasurable.indicator (hξm measurableSet_Ioi)
    · exact Eventually.of_forall fun y ↦ Eventually.of_forall fun ω ↦ by
        dsimp [F]
        split_ifs with h
        · exact le_rfl
        · simp
    · have hsub : {ω : Ω | ¬ Tendsto (fun y ↦ F y ω) (𝓝 x) (𝓝 (F x ω))} ⊆
          {ω : Ω | ξ ω = x} := by
        intro ω hω
        by_contra hne
        apply hω
        have hpos : 0 < |ξ ω - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hev : ∀ᶠ y in 𝓝 x, F y ω = F x ω := by
          filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
          rw [Metric.mem_ball, Real.dist_eq] at hy
          by_cases hx : x < ξ ω
          · have hpos' : 0 < ξ ω - x := sub_pos.mpr hx
            have habs : |ξ ω - x| = ξ ω - x := abs_of_pos hpos'
            rw [habs] at hy
            have hyx : y < ξ ω := by
              have : y - x ≤ |y - x| := le_abs_self (y - x)
              linarith
            simp [F, hx, hyx]
          · have hx' : ξ ω < x := lt_of_le_of_ne (le_of_not_gt hx) hne
            have hpos' : 0 < x - ξ ω := sub_pos.mpr hx'
            have habs : |ξ ω - x| = x - ξ ω := by
              rw [abs_sub_comm, abs_of_pos hpos']
            rw [habs] at hy
            have hnyx : ¬ y < ξ ω := by
              have : x - y ≤ |y - x| := by
                have h := neg_le_abs (y - x)
                linarith [abs_sub_comm y x]
              linarith
            simp [F, hx, hnyx]
        exact Filter.Tendsto.congr' (hev.mono fun y hy ↦ hy.symm) tendsto_const_nhds
      have hzero : P {ω : Ω | ¬ Tendsto (fun y ↦ F y ω) (𝓝 x) (𝓝 (F x ω))} = 0 := by
        apply measure_mono_null hsub
        have hset_eq : {ω : Ω | ξ ω = x} = ξ ⁻¹' {x} := by
          ext ω
          simp [Set.mem_preimage]
        rw [hset_eq]
        exact hnoatom x
      exact ae_iff.mpr hzero
  change Tendsto (fun y : ℝ ↦ ∫ ω in ξ ⁻¹' Set.Ioi y, γ ω ∂P) (𝓝 x)
    (𝓝 (∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P))
  rw [hF_eq x]
  exact Filter.Tendsto.congr' (Eventually.of_forall fun y ↦ (hF_eq y).symm) hlim

/-- Nonnegativity of the tail integral `x ↦ ∫_{ξ > x} γ`. -/
private lemma nonneg_g {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ γ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hξm : Measurable ξ)
    (hU : ∀ᵐ ω ∂P, 0 < ‖U ω‖)
    (hγ : HasDivergence ζ P (fun ω ↦ (‖U ω‖ ^ 2)⁻¹ • U ω) γ)
    (hg_cont : Continuous (fun x : ℝ ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P)) :
    ∀ x : ℝ, 0 ≤ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P := by
  intro x
  let g : ℝ → ℝ := fun y ↦ ∫ ω in ξ ⁻¹' Set.Ioi y, γ ω ∂P
  change 0 ≤ g x
  by_contra hx
  push Not at hx
  have hg_cont' : Continuous g := hg_cont
  have hopen : IsOpen {y : ℝ | g y < 0} := isOpen_Iio.preimage hg_cont'
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  let h : ℝ → ℝ := fun y ↦ max 0 (ε - |y - x|)
  have h_cont : Continuous h := by
    unfold h
    fun_prop
  have h_nonneg : ∀ y, 0 ≤ h y := fun y ↦ le_max_left _ _
  have h_comp : HasCompactSupport h := by
    refine HasCompactSupport.intro (isCompact_closedBall x ε) ?_
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hy
    unfold h
    rw [max_eq_left]
    linarith
  have h_x : h x = ε := by
    unfold h
    rw [sub_self, abs_zero, sub_zero, max_eq_right hε.le]
  have hprod_nonneg : ∀ y : ℝ, 0 ≤ -(h y * g y) := by
    intro y
    by_cases hy : h y = 0
    · simp [hy]
    · have hypos : 0 < h y := lt_of_le_of_ne (h_nonneg y) (Ne.symm hy)
      have hyball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hpos : 0 < ε - |y - x| := by
          by_contra hle
          push Not at hle
          have : h y = 0 := max_eq_left hle
          exact hy this
        linarith
      have hgy : g y < 0 := hball hyball
      nlinarith [hypos, hgy]
  let φ : ℝ → ℝ := fun y ↦ -(h y * g y)
  have hφ_cont : Continuous φ := (h_cont.mul hg_cont').neg
  have hφ_comp : HasCompactSupport φ := by
    have hmul : HasCompactSupport (fun y ↦ h y * g y) := h_comp.mul_right
    simpa [φ, Function.comp_def] using
      hmul.comp_left (g := Neg.neg) neg_zero
  have hφ_nonneg : ∀ y, 0 ≤ φ y := hprod_nonneg
  have hφx : φ x ≠ 0 := by
    have hval : φ x = -(ε * g x) := by simp [φ, h_x]
    have hpos : 0 < φ x := by
      rw [hval]
      nlinarith [hε, hx]
    exact hpos.ne'
  have hpos_int : 0 < ∫ y, φ y ∂volume :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hφ_cont hφ_comp hφ_nonneg hφx
  have hIP := integral_compactlySupported_eq hζ hζm hξ hξm hU hγ h_cont h_comp
  change ∫ y, h y ∂(P.map ξ) = ∫ y, h y * g y ∂volume at hIP
  have hnonneg : 0 ≤ ∫ y, h y ∂(P.map ξ) := integral_nonneg (fun y ↦ h_nonneg y)
  have hneg : ∫ y, h y * g y ∂volume < 0 := by
    have hφint : ∫ y, φ y ∂volume = -∫ y, h y * g y ∂volume := by
      rw [show φ = fun y ↦ -(h y * g y) from rfl, integral_neg]
    linarith
  linarith

/-- The pushforward measure is the weighted Lebesgue measure with density the tail integral. -/
private lemma map_eq_withDensity {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ γ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hξm : Measurable ξ)
    (hU : ∀ᵐ ω ∂P, 0 < ‖U ω‖)
    (hγ : HasDivergence ζ P (fun ω ↦ (‖U ω‖ ^ 2)⁻¹ • U ω) γ)
    (hg_cont : Continuous (fun x : ℝ ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P))
    (hg_nonneg : ∀ x : ℝ, 0 ≤ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P) :
    P.map ξ = volume.withDensity
      (fun x ↦ ENNReal.ofReal (∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P)) := by
  let g : ℝ → ℝ := fun x ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P
  have hg_cont' : Continuous g := hg_cont
  have hg_nonneg' : ∀ x, 0 ≤ g x := hg_nonneg
  have : IsLocallyFiniteMeasure
      (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (g x))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hg_cont'
  change P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let fR : ℝ → ℝ := f
  have hf_cont : Continuous fR := f.continuous
  have hf_comp : HasCompactSupport fR := f.hasCompactSupport
  have hIP := integral_compactlySupported_eq hζ hζm hξ hξm hU hγ hf_cont hf_comp
  change ∫ x, fR x ∂(P.map ξ) =
    ∫ x, fR x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (g x)))
  rw [hIP]
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume)
    (f := fun x : ℝ ↦ ENNReal.ofReal (g x))
    (ENNReal.measurable_ofReal.comp hg_cont'.measurable)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) fR]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_nonneg' x), smul_eq_mul]
    ring)

end GradientDensity

/-- [kallenberg2021], Theorem 21.31: if `Dξ` is almost surely nonzero and its normalized gradient
belongs to the divergence domain, the law of `ξ` has a continuous, nonnegative, bounded density
given by the tail integral of the divergence. -/
theorem continuous_bounded_density_of_hasDivergence_normalized_gradient {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {ξ γ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 2 ξ U) (hξm : Measurable ξ)
    (hU : ∀ᵐ ω ∂P, 0 < ‖U ω‖)
    (hγ : HasDivergence ζ P (fun ω ↦ (‖U ω‖ ^ 2)⁻¹ • U ω) γ) :
    let g : ℝ → ℝ := fun x ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  classical
  let g : ℝ → ℝ := fun x ↦ ∫ ω in ξ ⁻¹' Set.Ioi x, γ ω ∂P
  change Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hγ_int : Integrable γ P := hγ.2.1.1.integrable (by norm_num)
  have hnoatom : ∀ a : ℝ, P (ξ ⁻¹' {a}) = 0 :=
    GradientDensity.no_atom hζ hζm hξ hξm hU hγ
  have hg_cont : Continuous g := GradientDensity.continuous_g hξm hγ_int hnoatom
  have hg_nonneg : ∀ x, 0 ≤ g x :=
    GradientDensity.nonneg_g hζ hζm hξ hξm hU hγ hg_cont
  have hg_bound : ∃ C : ℝ, ∀ x, |g x| ≤ C := by
    refine ⟨∫ ω, ‖γ ω‖ ∂P, fun x ↦ ?_⟩
    exact GradientDensity.abs_tailIntegral_le hγ_int x
  have hmap : P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    GradientDensity.map_eq_withDensity hζ hζm hξ hξm hU hγ hg_cont hg_nonneg
  exact ⟨hg_cont, hg_nonneg, hg_bound, hmap⟩

end

end Kallenberg.Internal.MalliavinCalculus
