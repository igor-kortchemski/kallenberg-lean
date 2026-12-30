/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.KilledBrownianDensity
public import Kallenberg.Internal.PotentialTheory.RegularBoundaryLimits
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Auxiliary results: Decay of the killed density at regular boundary points and at large times

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledDensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Function

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

section RegularBoundary

/-- For `x ∈ D` and `s > 0`, the integral in the second variable of the killed density at time `s`
is the probability that the path has not left `D` at time `s`. -/
private lemma integral_killedDensity_eq_measure_lt_domainExitTime (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {s : ℝ≥0} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫ z, killedDensity Q D s x z = (Q x {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}).toReal := by
  have h1 : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s (fun _ ↦ 1) x =
      Q x {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} := by
    rw [killedTransitionENNReal]
    simp
  have h2 := killedTransitionENNReal_eq_lintegral hQ hD hs (f := fun _ ↦ 1) measurable_const hx
  simp only [mul_one] at h2
  have h3 : ENNReal.ofReal (∫ z, killedDensity Q D s x z) =
      Q x {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_killedDensity_right hQ hD hs x)
      (ae_of_all _ (killedDensity_nonneg hQ hD hs x)), ← h2, ← h1]
  rw [← h3, ENNReal.toReal_ofReal (integral_nonneg fun z ↦ killedDensity_nonneg hQ hD hs x z)]

/-- For `s, h > 0`, `x ∈ D` and any `y`, the killed density at time `s + h` is bounded by the
Gaussian factor at time `h` times the probability that the path has not left `D` at time `s`. -/
private lemma killedDensity_add_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) {s h : ℝ≥0} (hs : 0 < s) (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) :
    killedDensity Q D (s + h) x y ≤
      (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) * (Q x {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}).toReal := by
  have hC0 : 0 ≤ (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) := by positivity
  calc
    killedDensity Q D (s + h) x y = ∫ z, killedDensity Q D s x z * killedDensity Q D h z y :=
      killedDensity_add hQ hD hs hh x y
    _ ≤ ∫ z, killedDensity Q D s x z * (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) := by
      refine integral_mono_of_nonneg ?_ ((integrable_killedDensity_right hQ hD hs x).mul_const _) ?_
      · filter_upwards with z
        exact mul_nonneg (killedDensity_nonneg hQ hD hs x z) (killedDensity_nonneg hQ hD hh z y)
      · filter_upwards with z
        exact mul_le_mul_of_nonneg_left (killedDensity_le_rpow Q D h z y) (killedDensity_nonneg hQ hD hs x z)
    _ = (∫ z, killedDensity Q D s x z) * (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) := by
      rw [integral_mul_const]
    _ = (2 * Real.pi * (h : ℝ)) ^ (-(d : ℝ) / 2) * (Q x {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}).toReal := by
      rw [integral_killedDensity_eq_measure_lt_domainExitTime hQ hD hs hx, mul_comm]

/-- [kallenberg2021], Theorem 34.7 (ii): for `t > 0`, a regular boundary point `a` of an open set
`D`, and `y ∈ D`, `p_t^D(x, y) → 0` as `x → a` in `D`. The book also assumes `y ∈ D`; it is not
needed. -/
theorem tendsto_killedDensity_of_isRegularBoundaryPoint (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t)
    {a : EuclideanSpace ℝ (Fin d)} (ha : IsRegularBoundaryPoint Q D a) {y : EuclideanSpace ℝ (Fin d)} :
    Tendsto (fun x ↦ killedDensity Q D t x y) (𝓝[D] a) (𝓝 0) := by
  have hh : 0 < t / 2 := half_pos ht
  have ht2 : t / 2 + t / 2 = t := by ring
  let C : ℝ := (2 * Real.pi * ((t / 2 : ℝ≥0) : ℝ)) ^ (-(d : ℝ) / 2)
  have hlim : Tendsto (fun x ↦ C * (Q x {ω | ((t / 2 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω}).toReal)
      (𝓝[D] a) (𝓝 0) := by
    have h1 := (tendsto_measure_lt_domainExitTime_of_isRegularBoundaryPoint hQ hD ha hh).mono_left
      (nhdsWithin_le_nhds (s := D))
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have h3 : Tendsto (fun x ↦ C * (Q x {ω | ((t / 2 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω}).toReal)
        (𝓝[D] a) (𝓝 (C * 0)) := h2.const_mul C
    simpa using h3
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with x
    exact killedDensity_nonneg hQ hD ht x y
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have h := killedDensity_add_le hQ hD hh hh hx y
    rwa [ht2] at h

end RegularBoundary

section LargeTime

/-- The lower Lebesgue integral over `(t, ∞)` in `ℝ≥0` is the Lebesgue integral over `(t, ∞)` in
`ℝ`. -/
private lemma setLIntegral_Ioi_lebesgueNNReal_eq (F : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioi t, F s ∂lebesgueNNReal = ∫⁻ x in Set.Ioi (t : ℝ), F (Real.toNNReal x) := by
  rw [← lintegral_indicator measurableSet_Ioi]
  rw [Kallenberg.Internal.BrownianCalculus.lintegral_lebesgueNNReal_eq_setIntegral_toNNReal
    (F := (Set.Ioi t).indicator F)]
  have hfun : (fun x : ℝ ↦ (Set.Ioi t).indicator F x.toNNReal) =
      (Set.Ioi (t : ℝ)).indicator (fun y : ℝ ↦ F (Real.toNNReal y)) := by
    funext x
    by_cases hx : 0 ≤ x
    · have hiff : x.toNNReal ∈ Set.Ioi t ↔ x ∈ Set.Ioi (t : ℝ) := by
        rw [Set.mem_Ioi, Set.mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx]
      by_cases h : x.toNNReal ∈ Set.Ioi t
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hh ↦ h (hiff.2 hh))]
    · have hx' : x ∉ Set.Ioi (t : ℝ) := by
        rw [Set.mem_Ioi]
        have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
        linarith
      have hxn : x.toNNReal ∉ Set.Ioi t := by
        rw [Set.mem_Ioi, Real.toNNReal_of_nonpos (le_of_not_ge hx)]
        exact not_lt.2 zero_le
      rw [Set.indicator_of_notMem hxn, Set.indicator_of_notMem hx']
  rw [hfun, ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Set.Ioi (t : ℝ)
  · have hx0 : x ∈ Set.Ici (0 : ℝ) := by
      rw [Set.mem_Ici]
      exact (NNReal.coe_nonneg t).trans hx.le
    rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_cases hx0 : x ∈ Set.Ici (0 : ℝ)
    · rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx]
    · rw [Set.indicator_of_notMem hx0]

/-- For `d ≥ 3`, the tail integral of the Gaussian bound tends to `0` at infinity. -/
private lemma tendsto_setLIntegral_Ioi_rpow (hd : 3 ≤ d) :
    Tendsto (fun t : ℝ≥0 ↦ ∫⁻ s in Set.Ioi t,
      ENNReal.ofReal ((2 * Real.pi * (s : ℝ)) ^ (-(d : ℝ) / 2)) ∂lebesgueNNReal) atTop (𝓝 0) := by
  set a : ℝ := -(d : ℝ) / 2
  have ha : a < -1 := by
    have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [a]
    linarith
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (a + 1)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (y := -(a + 1)) (by linarith)
    simpa [neg_neg] using h
  have hrpow_nn : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ) ^ (a + 1)) atTop (𝓝 0) :=
    hrpow.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hlimR : Tendsto (fun t : ℝ≥0 ↦ (2 * Real.pi) ^ a * (-(t : ℝ) ^ (a + 1) / (a + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ -((t : ℝ) ^ (a + 1)) / (a + 1)) atTop (𝓝 0) := by
      simpa using hrpow_nn.neg.div_const (a + 1)
    simpa using h1.const_mul ((2 * Real.pi) ^ a)
  have hlimE : Tendsto (fun t : ℝ≥0 ↦
      ENNReal.ofReal ((2 * Real.pi) ^ a * (-(t : ℝ) ^ (a + 1) / (a + 1)))) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hlimR
    simpa [Function.comp_def] using h
  have heq : (fun t : ℝ≥0 ↦ ∫⁻ s in Set.Ioi t,
      ENNReal.ofReal ((2 * Real.pi * (s : ℝ)) ^ (-(d : ℝ) / 2)) ∂lebesgueNNReal) =ᶠ[atTop]
      (fun t : ℝ≥0 ↦ ENNReal.ofReal ((2 * Real.pi) ^ a * (-(t : ℝ) ^ (a + 1) / (a + 1)))) := by
    filter_upwards [Ioi_mem_atTop (1 : ℝ≥0)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
    have h1 : (∫⁻ s in Set.Ioi t, ENNReal.ofReal ((2 * Real.pi * (s : ℝ)) ^ a) ∂lebesgueNNReal) =
        ∫⁻ x in Set.Ioi (t : ℝ), ENNReal.ofReal ((2 * Real.pi * x) ^ a) := by
      rw [setLIntegral_Ioi_lebesgueNNReal_eq (fun s : ℝ≥0 ↦ ENNReal.ofReal ((2 * Real.pi * (s : ℝ)) ^ a)) t]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 ≤ x := htR.le.trans hx.le
      rw [Real.coe_toNNReal x hx0]
    change (∫⁻ s in Set.Ioi t, ENNReal.ofReal ((2 * Real.pi * (s : ℝ)) ^ a) ∂lebesgueNNReal) = _
    rw [h1]
    have hint : IntegrableOn (fun x : ℝ ↦ (2 * Real.pi * x) ^ a) (Set.Ioi (t : ℝ)) := by
      have h0 : IntegrableOn (fun x : ℝ ↦ (2 * Real.pi) ^ a * x ^ a) (Set.Ioi (t : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt ha htR).const_mul _
      refine h0.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
      have hx0 : 0 < x := htR.trans hx
      exact (Real.mul_rpow (by positivity) hx0.le).symm
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (t : ℝ))] (fun x : ℝ ↦ (2 * Real.pi * x) ^ a) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ Real.rpow_nonneg (by
        have hx0 : 0 < x := htR.trans hx
        positivity) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    have h2 : (∫ x in Set.Ioi (t : ℝ), (2 * Real.pi * x) ^ a) =
        ∫ x in Set.Ioi (t : ℝ), (2 * Real.pi) ^ a * x ^ a := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := htR.trans hx
      exact Real.mul_rpow (by positivity) hx0.le
    rw [h2, integral_const_mul, integral_Ioi_rpow_of_lt ha htR]
  exact hlimE.congr' heq.symm

/-- Every tail integral of the killed density is bounded by the Gaussian tail. -/
private lemma setLIntegral_killedDensity_le_rpow (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal ≤
      ∫⁻ s in Set.Ioi t, ENNReal.ofReal ((2 * Real.pi * (s : ℝ)) ^ (-(d : ℝ) / 2)) ∂lebesgueNNReal := by
  refine setLIntegral_mono_ae ?_ ?_
  · refine ContinuousOn.aemeasurable ?_ measurableSet_Ioi
    have hcont : ContinuousOn (fun s : ℝ≥0 ↦ (2 * Real.pi * (s : ℝ)) ^ (-(d : ℝ) / 2)) (Set.Ioi t) := by
      refine ContinuousOn.rpow_const ?_ ?_
      · fun_prop
      · intro s hs
        left
        have hs' : (t : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.2 hs
        have hs0 : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg t) hs'
        exact mul_ne_zero (by positivity) hs0.ne'
    exact ENNReal.continuous_ofReal.comp_continuousOn hcont
  · filter_upwards with s hs
    exact ENNReal.ofReal_le_ofReal (killedDensity_le_rpow Q D s x y)

/-- Step for [kallenberg2021], Lemma 34.9, the case `d ≥ 3`: the tail integrals of the killed
density tend to `0` uniformly. -/
private lemma tendsto_iSup_lintegral_killedDensity_of_three_le (hd : 3 ≤ d) :
    Tendsto (fun t : ℝ≥0 ↦ ⨆ x ∈ D, ⨆ y ∈ D, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_setLIntegral_Ioi_rpow hd)
    ?_ ?_
  · filter_upwards with t
    exact zero_le
  · filter_upwards with t
    refine iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ ?_
    exact setLIntegral_killedDensity_le_rpow t x y

/-- In dimension `d ≥ 1` and for `M ≥ 0`, the Gaussian law `Q 0` gives mass `< 1` to the closed ball
of radius `M` at time `1`. -/
private lemma measure_norm_eval_le_lt_one [NeZero d] (hQ : IsBrownianFamily Q) {M : ℝ} (hM : 0 ≤ M) :
    Q 0 {ω | ‖ω.1 1‖ ≤ M} < 1 := by
  have : IsProbabilityMeasure (Q 0) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure 0
  have hpos : 0 < d := Nat.pos_of_neZero d
  let i : Fin d := ⟨0, hpos⟩
  let y₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (M + 1)
  have hy₀ : ‖y₀‖ = M + 1 := by
    rw [show y₀ = EuclideanSpace.single i (M + 1) from rfl, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < M + 1)]
  have hmeasU : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | M < ‖ω.1 1‖} :=
    measurableSet_lt measurable_const
      (continuous_norm.measurable.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 1))
  have hmeasBall : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | M < ‖y‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hlin : Q 0 {ω | M < ‖ω.1 1‖} =
      ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | M < ‖y‖}, brownianDensity d 1 y := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := {y | M < ‖y‖}.indicator 1
    have hg : Measurable g := measurable_one.indicator hmeasBall
    rw [← lintegral_indicator_one hmeasU]
    calc
      ∫⁻ ω, {ω | M < ‖ω.1 1‖}.indicator 1 ω ∂Q 0
          = ∫⁻ ω, g (ω.1 1) ∂Q 0 := by
              refine lintegral_congr fun ω ↦ ?_
              by_cases h : M < ‖ω.1 1‖ <;> simp [g, h]
      _ = ∫⁻ y, brownianDensity d 1 (0 - y) * g y :=
              lintegral_brownianFamily_eval hQ one_pos hg 0
      _ = ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | M < ‖y‖}, brownianDensity d 1 y := by
              rw [← lintegral_indicator hmeasBall]
              refine lintegral_congr fun y ↦ ?_
              rw [zero_sub, Kallenberg.Internal.LocalTime.brownianDensity_neg d 1 y]
              by_cases h : M < ‖y‖ <;> simp [g, h]
  have hposU : 0 < Q 0 {ω | M < ‖ω.1 1‖} := by
    rw [hlin]
    have hball_sub : Metric.ball y₀ (1 / 2) ⊆ {y : EuclideanSpace ℝ (Fin d) | M < ‖y‖} := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      change M < ‖y‖
      have h1 : ‖y₀‖ - ‖y - y₀‖ ≤ ‖y‖ := by
        have h2 := norm_sub_norm_le y₀ y
        rw [norm_sub_rev] at h2
        linarith
      linarith
    let C : ℝ := (2 * Real.pi * (1 : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(M + 3 / 2) ^ 2 / (2 * 1))
    have hCpos : 0 < C := by positivity
    have hle_ball : ∫⁻ y in Metric.ball y₀ (1 / 2), ENNReal.ofReal C ≤
        ∫⁻ y in Metric.ball y₀ (1 / 2), brownianDensity d 1 y := by
      refine setLIntegral_mono (Kallenberg.Internal.LocalTime.measurable_brownianDensity_right d 1) ?_
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hnorm_le : ‖y‖ ≤ M + 3 / 2 := by
        have h1 : ‖y‖ ≤ ‖y₀‖ + ‖y - y₀‖ := by
          have h2 := norm_add_le y₀ (y - y₀)
          rw [add_sub_cancel] at h2
          exact h2
        rw [hy₀] at h1
        linarith
      have hsq : ‖y‖ ^ 2 ≤ (M + 3 / 2) ^ 2 := by
        have h0 : 0 ≤ ‖y‖ := norm_nonneg _
        have h1 : 0 ≤ M + 3 / 2 := by linarith
        nlinarith
      have hexp : -(M + 3 / 2) ^ 2 / (2 * 1) ≤ -(‖y‖ ^ 2) / (2 * 1) := by
        have h1 := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * 1 by norm_num)
        linarith
      have hdens : brownianDensity d 1 y =
          ENNReal.ofReal ((2 * Real.pi * (1 : ℝ)) ^ (-(d : ℝ) / 2) *
            Real.exp (-(‖y‖ ^ 2) / (2 * (1 : ℝ)))) := by
        rw [brownianDensity]
        simp only [NNReal.coe_one]
      rw [hdens]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbase : 0 ≤ (2 * Real.pi * (1 : ℝ)) ^ (-(d : ℝ) / 2) := by positivity
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hbase
    have hpos_ball : 0 < ∫⁻ y in Metric.ball y₀ (1 / 2), ENNReal.ofReal C ∂volume := by
      rw [lintegral_const]
      have hvol : ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.ball y₀ (1 / 2))) Set.univ =
          volume (Metric.ball y₀ (1 / 2)) := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      rw [hvol]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hCpos).ne' (Metric.measure_ball_pos volume y₀ (by norm_num)).ne'
    have h1 : 0 < ∫⁻ y in Metric.ball y₀ (1 / 2), brownianDensity d 1 y := lt_of_lt_of_le hpos_ball hle_ball
    exact lt_of_lt_of_le h1 (lintegral_mono_set hball_sub)
  have hmeas_le : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ‖ω.1 1‖ ≤ M} :=
    measurableSet_le (continuous_norm.measurable.comp (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 1))
      measurable_const
  have hfin := measure_add_measure_compl (μ := Q 0) (s := {ω | ‖ω.1 1‖ ≤ M}) hmeas_le
  have hcompl : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ‖ω.1 1‖ ≤ M}ᶜ =
      {ω | M < ‖ω.1 1‖} := by
    ext ω
    simp [not_le]
  rw [hcompl, measure_univ] at hfin
  have hne_top : Q 0 {ω | ‖ω.1 1‖ ≤ M} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hfin]
    exact le_self_add
  have hlt : Q 0 {ω | ‖ω.1 1‖ ≤ M} + 0 <
      Q 0 {ω | ‖ω.1 1‖ ≤ M} + Q 0 {ω | M < ‖ω.1 1‖} :=
    (WithTop.add_lt_add_iff_left hne_top).2 hposU
  rw [hfin, add_zero] at hlt
  exact hlt

/-- For `x ∈ D`, the probability that the path stays in `D` up to time `1` is at most the
probability that the Gaussian increment at time `1` stays within the diameter bound `M`, uniformly
in `x ∈ D`. -/
private lemma measure_exit_le_rho (hQ : IsBrownianFamily Q)
    {M : ℝ} (hM : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ M) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Q x {ω | ((1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} ≤ Q 0 {ω | ‖ω.1 1‖ ≤ M} := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hsub : {ω | ((1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} ⊆ {ω | ‖ω.1 1 - x‖ ≤ M} := by
    intro ω hω
    have hmem : ω.1 1 ∈ D := domainExitTime_mem_of_lt ω one_pos hω
    exact hM (ω.1 1) hmem x hx
  refine (measure_mono hsub).trans ?_
  have hS : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ‖ω.1 1 - x‖ ≤ M} :=
    measurableSet_le (continuous_norm.measurable.comp ((Kallenberg.Internal.LocalTime.measurable_continuousPath_eval 1).sub_const x))
      measurable_const
  rw [hT.eq_map_zero x, Measure.map_apply (Kallenberg.Internal.LocalTime.measurable_translatePath x) hS]
  have hpre : (Kallenberg.Internal.LocalTime.translatePath x) ⁻¹' {ω | ‖ω.1 1 - x‖ ≤ M} = {ω | ‖ω.1 1‖ ≤ M} := by
    ext ω
    change ‖(x + ω.1 1) - x‖ ≤ M ↔ ‖ω.1 1‖ ≤ M
    rw [add_sub_cancel_left]
  rw [hpre]

/-- The geometric bound on the exit probability: for `x ∈ D` and `n : ℕ`, `Q x {n < ζ_D} ≤ ρ^n`,
where `ρ = Q 0 {‖ω_1‖ ≤ M}`. -/
private lemma measure_lt_domainExitTime_le_pow (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {M : ℝ} (hM : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ M) :
    ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), x ∈ D →
      Q x {ω | (n : WithTop ℝ≥0) < domainExitTime D ω} ≤ (Q 0 {ω | ‖ω.1 1‖ ≤ M}) ^ n := by
  have hT := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  intro n
  induction n with
  | zero =>
      intro x hx
      have : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
      simpa using (prob_le_one (μ := Q x) (s := {ω | ((0 : ℕ) : WithTop ℝ≥0) < domainExitTime D ω}))
  | succ n ih =>
      intro x hx
      have : IsProbabilityMeasure (Q x) := hT.isMarkovKernel.isProbabilityMeasure x
      let A : ℕ → Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
        fun k ↦ {ω | (k : WithTop ℝ≥0) < domainExitTime D ω}
      have hA_meas (k : ℕ) : MeasurableSet (A k) :=
        measurableSet_lt measurable_const (measurable_domainExitTime hD)
      have hcast (k : ℕ) : ((k + 1 : ℕ) : WithTop ℝ≥0) = ((k : ℕ) : WithTop ℝ≥0) + (1 : WithTop ℝ≥0) := by
        rw [Nat.cast_add, Nat.cast_one]
      have hset : A (n + 1) = A n ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.shift (n : ℝ≥0)) ⁻¹' A 1 := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, A]
        constructor
        · intro h
          have hn_lt : ((n : ℕ) : WithTop ℝ≥0) < domainExitTime D ω := by
            have hle : ((n : ℕ) : WithTop ℝ≥0) < ((n + 1 : ℕ) : WithTop ℝ≥0) := by
              exact_mod_cast Nat.lt_succ_self n
            exact hle.trans h
          have heq := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift (n : ℝ≥0) ω hn_lt
          have h1 : ((1 : ℕ) : WithTop ℝ≥0) < domainExitTime D (ω.shift (n : ℝ≥0)) := by
            rw [hcast n, heq] at h
            simpa using (WithTop.add_lt_add_iff_left (WithTop.coe_ne_top)).1 h
          exact ⟨hn_lt, h1⟩
        · rintro ⟨hn_lt, h1⟩
          have heq := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift (n : ℝ≥0) ω hn_lt
          have h1' : (1 : WithTop ℝ≥0) < domainExitTime D (ω.shift (n : ℝ≥0)) := by
            simpa using h1
          rw [hcast n, heq]
          exact (WithTop.add_lt_add_iff_left (WithTop.coe_ne_top)).2 h1'
      have hF : MeasurableSet[Filtration.pathRightCont Continuous (n : ℝ≥0)] (A n) := by
        have h := (isStoppingTime_domainExitTime hD (n : ℝ≥0)).compl
        have e : A n = {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω ≤ (n : ℝ≥0)}ᶜ := by
          ext ω
          simp [A, not_le]
        rw [e]
        exact h
      have hstep : Q x (A (n + 1)) =
          ∫⁻ ω in A n, Q (ω.1 (n : ℝ≥0)) (A 1) ∂Q x := by
        have hsh : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.shift (n : ℝ≥0)) :=
          Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
        rw [hset]
        have h1 : Q x (A n ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.shift (n : ℝ≥0)) ⁻¹' A 1) =
            ∫⁻ ω in A n, (A 1).indicator 1 (ω.shift (n : ℝ≥0)) ∂Q x := by
          rw [← lintegral_indicator_one ((hA_meas n).inter (hsh (hA_meas 1))), ← lintegral_indicator (hA_meas n)]
          refine lintegral_congr fun ω ↦ ?_
          by_cases hmem : ω ∈ A n ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.shift (n : ℝ≥0)) ⁻¹' A 1
          · have h1 : ω ∈ A n := hmem.1
            have h2 : ω.shift (n : ℝ≥0) ∈ A 1 := hmem.2
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
            rfl
          · have h1 : ¬ (ω ∈ A n ∧ ω.shift (n : ℝ≥0) ∈ A 1) := fun hh ↦ hmem ⟨hh.1, hh.2⟩
            rw [Set.indicator_of_notMem hmem]
            by_cases hn : ω ∈ A n
            · have h2 : ω.shift (n : ℝ≥0) ∉ A 1 := fun hh ↦ h1 ⟨hn, hh⟩
              rw [Set.indicator_of_mem hn, Set.indicator_of_notMem h2]
            · rw [Set.indicator_of_notMem hn]
        rw [h1, hT.setLIntegral_shift_const x (n : ℝ≥0) hF
          (ξ := (A 1).indicator 1) (measurable_one.indicator (hA_meas 1))]
        refine lintegral_congr fun ω ↦ ?_
        rw [lintegral_indicator_one (hA_meas 1)]
      have hA1 : A 1 = {ω | ((1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} := by
        simp [A]
      have hbound_pt : ∀ᵐ ω ∂Q x, ω ∈ A n → Q (ω.1 (n : ℝ≥0)) (A 1) ≤ Q 0 {ω | ‖ω.1 1‖ ≤ M} := by
        cases n with
        | zero =>
            filter_upwards [hT.ae_eval_zero x] with ω hω0 _
            have h0 : (ω.1 ((0 : ℕ) : ℝ≥0)) = x := by simpa using hω0
            rw [h0, hA1]
            exact measure_exit_le_rho hQ hM hx
        | succ m =>
            filter_upwards with ω hω
            rw [hA1]
            exact measure_exit_le_rho hQ hM
              (domainExitTime_mem_of_lt ω (by positivity) hω)
      calc
        Q x (A (n + 1)) = ∫⁻ ω in A n, Q (ω.1 (n : ℝ≥0)) (A 1) ∂Q x := hstep
        _ ≤ ∫⁻ ω in A n, Q 0 {ω | ‖ω.1 1‖ ≤ M} ∂Q x :=
              setLIntegral_mono_ae measurable_const.aemeasurable (hbound_pt.mono fun ω h hω ↦ h hω)
        _ = Q 0 {ω | ‖ω.1 1‖ ≤ M} * Q x (A n) := by
              rw [lintegral_const]
              have hvol : ((Q x).restrict (A n)) Set.univ = Q x (A n) := by
                rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
              rw [hvol]
        _ ≤ Q 0 {ω | ‖ω.1 1‖ ≤ M} * (Q 0 {ω | ‖ω.1 1‖ ≤ M}) ^ n := by
              gcongr
              exact ih x hx
        _ = (Q 0 {ω | ‖ω.1 1‖ ≤ M}) ^ (n + 1) := by
              rw [pow_succ, mul_comm]

/-- For `s ∈ (n+1, n+2]` with `x, y ∈ D`, the killed density is bounded by `(2π)^{-d/2} ρ^n`. -/
private lemma killedDensity_le_mul_pow_of_mem_Ioc (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {M : ℝ} (hM : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ M) (hρ : Q 0 {ω | ‖ω.1 1‖ ≤ M} < 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (y : EuclideanSpace ℝ (Fin d)) (n : ℕ) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0)) :
    killedDensity Q D s x y ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * ((Q 0 {ω | ‖ω.1 1‖ ≤ M}) ^ n).toReal := by
  have hs1 : (1 : ℝ≥0) < s := by
    have hle : (1 : ℝ≥0) ≤ ((n + 1 : ℕ) : ℝ≥0) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact lt_of_le_of_lt hle hs.1
  have hsub0 : 0 < s - 1 := tsub_pos_of_lt hs1
  have hadd : s - 1 + 1 = s := tsub_add_cancel_of_le hs1.le
  have hle := killedDensity_add_le hQ hD hsub0 one_pos hx y
  rw [hadd] at hle
  have hsub_gt : (n : ℝ≥0) < s - 1 := by
    rw [lt_tsub_iff_right]
    simpa [Nat.cast_add, Nat.cast_one] using hs.1
  have hprob : Q x {ω | ((s - 1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} ≤
      (Q 0 {ω | ‖ω.1 1‖ ≤ M}) ^ n := by
    have hmono : {ω | ((s - 1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} ⊆
        {ω | ((n : ℕ) : WithTop ℝ≥0) < domainExitTime D ω} := by
      intro ω hω
      exact (WithTop.coe_lt_coe.2 hsub_gt).trans hω
    exact (measure_mono hmono).trans (measure_lt_domainExitTime_le_pow hQ hD hM n x hx)
  have hne : (Q 0 {ω | ‖ω.1 1‖ ≤ M}) ^ n ≠ ⊤ :=
    (WithTop.pow_lt_top (hρ.trans ENNReal.one_lt_top)).ne
  have hprobR : (Q x {ω | ((s - 1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω}).toReal ≤
      ((Q 0 {ω | ‖ω.1 1‖ ≤ M}) ^ n).toReal := ENNReal.toReal_mono hne hprob
  have hle' : killedDensity Q D s x y ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        (Q x {ω | ((s - 1 : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω}).toReal := by
    simpa using hle
  exact hle'.trans (mul_le_mul_of_nonneg_left hprobR (by positivity))

/-- A bounded set of a normed space has finite diameter. -/
private lemma exists_diameter_bound_of_isBounded (hB : Bornology.IsBounded D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ M := by
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  refine ⟨max (2 * R) 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
  have hyR : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hR hy)
  calc
    ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ R + R := add_le_add hxR hyR
    _ = 2 * R := by ring
    _ ≤ max (2 * R) 0 := le_max_left _ _

/-- The geometric tail sum `∑' n, (if N ≤ n then R^n else 0)` equals `R^N (1 - R)⁻¹`. -/
private lemma tsum_ite_ge_pow (R : ℝ≥0∞) (N : ℕ) :
    ∑' n : ℕ, (if N ≤ n then R ^ n else 0) = R ^ N * (1 - R)⁻¹ := by
  induction N with
  | zero =>
      simp [ENNReal.tsum_geometric]
  | succ N ih =>
      rw [tsum_eq_zero_add' ENNReal.summable]
      have h0 : (if N + 1 ≤ 0 then R ^ 0 else 0) = 0 := by simp
      rw [h0, zero_add]
      have h1 : ∀ n : ℕ, (if N + 1 ≤ n + 1 then R ^ (n + 1) else 0) =
          R * (if N ≤ n then R ^ n else 0) := by
        intro n
        by_cases h : N ≤ n
        · have h' : N + 1 ≤ n + 1 := Nat.succ_le_succ h
          rw [ite_eq_left h', ite_eq_left h, pow_succ']
        · have h' : ¬ N + 1 ≤ n + 1 := fun hh ↦ h (Nat.succ_le_succ_iff.1 hh)
          rw [ite_eq_right h', ite_eq_right h, mul_zero]
      simp_rw [h1]
      rw [ENNReal.tsum_mul_left, ih, pow_succ']
      ac_rfl

/-- The geometric tail sum tends to `0` as `N → ∞`. -/
private lemma tendsto_tsum_ge_pow_atTop {R : ℝ≥0∞} (hR : R < 1) (C : ℝ≥0∞) (hC : C ≠ ⊤) :
    Tendsto (fun N : ℕ ↦ ∑' n : ℕ, (if N ≤ n then C * R ^ n else 0)) atTop (𝓝 0) := by
  have h1 : (fun N : ℕ ↦ ∑' n : ℕ, (if N ≤ n then C * R ^ n else 0)) =
      fun N : ℕ ↦ (C * (1 - R)⁻¹) * R ^ N := by
    funext N
    calc
      ∑' n : ℕ, (if N ≤ n then C * R ^ n else 0)
          = ∑' n : ℕ, C * (if N ≤ n then R ^ n else 0) := by
              refine tsum_congr fun n ↦ ?_
              by_cases h : N ≤ n <;> simp [h]
      _ = C * ∑' n : ℕ, (if N ≤ n then R ^ n else 0) := ENNReal.tsum_mul_left
      _ = C * (R ^ N * (1 - R)⁻¹) := by rw [tsum_ite_ge_pow]
      _ = (C * (1 - R)⁻¹) * R ^ N := by ac_rfl
  rw [h1]
  have h2 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hR
  have hsub_ne : (1 - R) ≠ 0 := by
    intro h0
    exact (not_le_of_gt hR) (tsub_eq_zero_iff_le.1 h0)
  have hinv_ne : (1 - R)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hsub_ne
  have h3 := ENNReal.Tendsto.const_mul (a := C * (1 - R)⁻¹) h2 (Or.inr (ENNReal.mul_ne_top hC hinv_ne))
  simpa using h3

/-- Step for [kallenberg2021], Lemma 34.9, the case of a bounded open set: the tail integrals of the
killed density tend to `0` uniformly. -/
private lemma tendsto_iSup_lintegral_killedDensity_of_isBounded [NeZero d] (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hb : Bornology.IsBounded D) :
    Tendsto (fun t : ℝ≥0 ↦ ⨆ x ∈ D, ⨆ y ∈ D, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal)
      atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_diameter_bound_of_isBounded (D := D) hb
  let ρ : ℝ≥0∞ := Q 0 {ω | ‖ω.1 1‖ ≤ M}
  have hρ : ρ < 1 := measure_norm_eval_le_lt_one hQ hM0
  let r : ℝ := ρ.toReal
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hr1 : r < 1 := by
    have hlt := (ENNReal.toReal_lt_toReal hρ.ne_top ENNReal.one_ne_top).2 hρ
    simpa using hlt
  let C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hC0 : 0 ≤ C := by positivity
  let R : ℝ≥0∞ := ENNReal.ofReal r
  have hR : R < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hr1
  let C' : ℝ≥0∞ := ENNReal.ofReal C
  have hterm : ∀ n : ℕ, ENNReal.ofReal (C * r ^ n) = C' * R ^ n := by
    intro n
    rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_pow hr0]
  have hIoc : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)), x ∈ D → ∀ y : EuclideanSpace ℝ (Fin d),
      ∫⁻ s in Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0),
          ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal ≤ ENNReal.ofReal (C * r ^ n) := by
    intro n x hx y
    have hbound : ∀ s ∈ Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0),
        ENNReal.ofReal (killedDensity Q D s x y) ≤ ENNReal.ofReal (C * r ^ n) := by
      intro s hs
      have h := killedDensity_le_mul_pow_of_mem_Ioc hQ hD hM hρ hx y n hs
      rw [ENNReal.toReal_pow] at h
      exact ENNReal.ofReal_le_ofReal h
    calc
      _ ≤ ∫⁻ s in Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0),
            ENNReal.ofReal (C * r ^ n) ∂lebesgueNNReal :=
            setLIntegral_mono measurable_const hbound
      _ = ENNReal.ofReal (C * r ^ n) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
              Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
            have hsub0 : ((n + 2 : ℕ) : ℝ≥0) - ((n + 1 : ℕ) : ℝ≥0) = 1 := by
              have h : ((n + 2 : ℕ) : ℝ≥0) = ((n + 1 : ℕ) : ℝ≥0) + 1 := by
                push_cast
                ring
              rw [h, add_tsub_cancel_left]
            rw [← ENNReal.coe_sub, hsub0]
            simp
  let T : ℕ → ℝ≥0∞ := fun N ↦ ∑' n : ℕ, (if N ≤ n then ENNReal.ofReal (C * r ^ n) else 0)
  have hT : Tendsto T atTop (𝓝 0) := by
    have hcongr : T = fun N : ℕ ↦ ∑' n : ℕ, (if N ≤ n then C' * R ^ n else 0) := by
      funext N
      refine tsum_congr fun n ↦ ?_
      rw [← hterm n]
    rw [hcongr]
    exact tendsto_tsum_ge_pow_atTop hR C' ENNReal.ofReal_ne_top
  have hceil_tendsto : Tendsto (fun t : ℝ≥0 ↦ ⌈t⌉₊) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [Ioi_mem_atTop (N : ℝ≥0)] with t ht
    have hN : (N : ℝ≥0) ≤ t := ht.le
    exact_mod_cast le_trans hN (Nat.le_ceil t)
  have hupper_tendsto : Tendsto (fun t : ℝ≥0 ↦ T (⌈t⌉₊ - 2)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ≥0 ↦ ⌈t⌉₊ - 2) atTop atTop := by
      rw [tendsto_atTop]
      intro N
      filter_upwards [hceil_tendsto.eventually (Ici_mem_atTop (N + 2))] with t ht
      have ht' : N + 2 ≤ ⌈t⌉₊ := ht
      omega
    exact hT.comp hsub
  have hF_le : ∀ᶠ t : ℝ≥0 in atTop,
      (⨆ x ∈ D, ⨆ y ∈ D, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal) ≤
        T (⌈t⌉₊ - 2) := by
    filter_upwards [Ici_mem_atTop (2 : ℝ≥0)] with t ht2
    have ht1 : (1 : ℝ≥0) ≤ t := le_trans (by norm_num) ht2
    have hpw : Pairwise (Disjoint on fun n : ℕ ↦
        Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0)) := by
      intro m n hmn
      change Disjoint (Set.Ioc ((m + 1 : ℕ) : ℝ≥0) ((m + 2 : ℕ) : ℝ≥0))
        (Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0))
      rcases lt_or_gt_of_ne hmn with h | h
      · refine Set.Ioc_disjoint_Ioc_of_le ?_
        exact_mod_cast (by omega : m + 2 ≤ n + 1)
      · exact (Set.Ioc_disjoint_Ioc_of_le (a := ((n + 1 : ℕ) : ℝ≥0)) (b := ((n + 2 : ℕ) : ℝ≥0))
          (c := ((m + 1 : ℕ) : ℝ≥0)) (d := ((m + 2 : ℕ) : ℝ≥0)) (by
            exact_mod_cast (by omega : n + 2 ≤ m + 1))).symm
    have hcover : Set.Ioi t ⊆ ⋃ n : ℕ,
        (if ⌈t⌉₊ ≤ n + 2 then Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0) else ∅) := by
      intro s hs
      have hs1 : (1 : ℝ≥0) < s := lt_of_le_of_lt ht1 hs
      have hceil2 : 2 ≤ ⌈s⌉₊ := by
        have h1 : (1 : ℕ) < ⌈s⌉₊ := Nat.lt_ceil.2 (by simpa using hs1)
        omega
      refine Set.mem_iUnion.2 ⟨⌈s⌉₊ - 2, ?_⟩
      have hsub1 : (⌈s⌉₊ - 2) + 1 = ⌈s⌉₊ - 1 := by omega
      have hsub2 : (⌈s⌉₊ - 2) + 2 = ⌈s⌉₊ := by omega
      have hlt : ((⌈s⌉₊ - 1 : ℕ) : ℝ≥0) < s := by
        by_contra h
        have hle : ((⌈s⌉₊ - 1 : ℕ) : ℝ≥0) ≥ s := le_of_not_gt h
        have h' : ⌈s⌉₊ ≤ ⌈s⌉₊ - 1 := Nat.ceil_le.2 hle
        omega
      have hle : s ≤ ((⌈s⌉₊ : ℕ) : ℝ≥0) := Nat.le_ceil s
      have hcond : ⌈t⌉₊ ≤ (⌈s⌉₊ - 2) + 2 := by
        rw [hsub2]
        exact (Nat.ceil_mono hs.le)
      rw [ite_eq_left hcond]
      simp only [Set.mem_Ioc]
      exact ⟨by rw [hsub1]; exact hlt, by rw [hsub2]; exact hle⟩
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y _ ↦ ?_
    calc
      ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal
          ≤ ∫⁻ s in ⋃ n : ℕ, (if ⌈t⌉₊ ≤ n + 2 then
                Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0) else ∅),
              ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal :=
            lintegral_mono_set hcover
      _ = ∑' n : ℕ, ∫⁻ s in (if ⌈t⌉₊ ≤ n + 2 then
                Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0) else ∅),
              ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal := by
            refine lintegral_iUnion ?_ ?_ _
            · intro n
              by_cases h : ⌈t⌉₊ ≤ n + 2
              · rw [ite_eq_left h]
                exact measurableSet_Ioc
              · rw [ite_eq_right h]
                exact MeasurableSet.empty
            · intro m n hmn
              have hdisj := hpw hmn
              change Disjoint (Set.Ioc ((m + 1 : ℕ) : ℝ≥0) ((m + 2 : ℕ) : ℝ≥0))
                (Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0)) at hdisj
              change Disjoint (if ⌈t⌉₊ ≤ m + 2 then Set.Ioc ((m + 1 : ℕ) : ℝ≥0) ((m + 2 : ℕ) : ℝ≥0) else ∅)
                (if ⌈t⌉₊ ≤ n + 2 then Set.Ioc ((n + 1 : ℕ) : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0) else ∅)
              by_cases hm : ⌈t⌉₊ ≤ m + 2
              · by_cases hn : ⌈t⌉₊ ≤ n + 2
                · rw [ite_eq_left hm, ite_eq_left hn]
                  exact hdisj
                · rw [ite_eq_left hm, ite_eq_right hn]
                  simp
              · rw [ite_eq_right hm]
                simp
      _ ≤ ∑' n : ℕ, (if ⌈t⌉₊ ≤ n + 2 then ENNReal.ofReal (C * r ^ n) else 0) := by
            refine ENNReal.tsum_le_tsum fun n ↦ ?_
            by_cases h : ⌈t⌉₊ ≤ n + 2
            · rw [ite_eq_left h, ite_eq_left h]
              exact hIoc n x hx y
            · rw [ite_eq_right h, ite_eq_right h]
              simp
      _ ≤ ∑' n : ℕ, (if ⌈t⌉₊ - 2 ≤ n then ENNReal.ofReal (C * r ^ n) else 0) := by
            refine ENNReal.tsum_le_tsum fun n ↦ ?_
            by_cases h : ⌈t⌉₊ ≤ n + 2
            · rw [ite_eq_left h]
              have hle' : ⌈t⌉₊ - 2 ≤ n := by omega
              rw [ite_eq_left hle']
            · rw [ite_eq_right h]
              simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ hF_le
  exact Eventually.of_forall fun _ ↦ zero_le

/-- [kallenberg2021], Lemma 34.9: for an open set `D` of `ℝ^d`, `d ≥ 1`, bounded if `d ≤ 2`, the
integrals `∫_t^∞ p_s^D(x, y) ds` tend to `0` as `t → ∞`, uniformly for `x` and `y` in `D`. -/
theorem tendsto_iSup_lintegral_killedDensity_atTop [NeZero d] (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hb : d ≤ 2 → Bornology.IsBounded D) :
    Tendsto (fun t : ℝ≥0 ↦ ⨆ x ∈ D, ⨆ y ∈ D, ∫⁻ s in Set.Ioi t, ENNReal.ofReal (killedDensity Q D s x y) ∂lebesgueNNReal) atTop (𝓝 0) := by
  by_cases hd : 3 ≤ d
  · exact tendsto_iSup_lintegral_killedDensity_of_three_le hd
  · have hle : d ≤ 2 := by omega
    exact tendsto_iSup_lintegral_killedDensity_of_isBounded hQ hD (hb hle)

end LargeTime

end Kallenberg.Internal.PotentialTheory
