/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.ProductStein
public import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
public import Kallenberg.Internal.MalliavinCalculus.CylinderDensity
public import Kallenberg.Internal.MalliavinCalculus.GraphLimits
public import Kallenberg.Internal.MalliavinCalculus.GaussianStein
public import Kallenberg.Internal.MalliavinCalculus.SmoothMoments
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Auxiliary results: Derivative on compact null levels

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

private noncomputable def levelBump (K : Set ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x K)

private noncomputable def levelPrimitive (K : Set ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in 0..x, levelBump K n t

private lemma continuous_levelBump (K : Set ℝ) (n : ℕ) : Continuous (levelBump K n) := by
  apply Continuous.max continuous_const
  apply Continuous.sub continuous_const
  exact continuous_const.mul (Metric.continuous_infDist_pt K)

private lemma levelBump_nonneg (K : Set ℝ) (n : ℕ) (x : ℝ) : 0 ≤ levelBump K n x :=
  le_max_left _ _

private lemma levelBump_le_one (K : Set ℝ) (n : ℕ) (x : ℝ) : levelBump K n x ≤ 1 := by
  apply max_le zero_le_one
  have hd : 0 ≤ Metric.infDist x K := Metric.infDist_nonneg
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  nlinarith

private lemma levelBump_eq_one_of_mem {K : Set ℝ} {x : ℝ} (hx : x ∈ K) (n : ℕ) :
    levelBump K n x = 1 := by
  simp [levelBump, Metric.infDist_zero_of_mem hx]

private lemma hasCompactSupport_levelBump {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) : HasCompactSupport (levelBump K n) := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (R + 1))
  intro x hx
  by_contra hb
  have hpos : 0 < levelBump K n x := (levelBump_nonneg K n x).lt_of_ne' hb
  have hsecond : 0 < 1 - ((n : ℝ) + 1) * Metric.infDist x K := by
    simpa [levelBump] using hpos
  have hprod : ((n : ℝ) + 1) * Metric.infDist x K < 1 := by linarith
  have hd : Metric.infDist x K < 1 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hd0 : 0 ≤ Metric.infDist x K := Metric.infDist_nonneg
    nlinarith
  obtain ⟨y, hyK, hxy⟩ := (Metric.infDist_lt_iff hne).1 hd
  have hnorm : ‖x‖ ≤ R + 1 := by
    calc
      ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ = dist x y + ‖y‖ := by rw [dist_eq_norm]
      _ ≤ R + 1 := by
        have hy := hR y hyK
        linarith
  exact hx (by simpa [Real.norm_eq_abs] using hnorm)

private lemma integrable_levelBump {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    Integrable (levelBump K n) volume :=
  (continuous_levelBump K n).integrable_of_hasCompactSupport (hasCompactSupport_levelBump hK hne n)

private lemma hasDerivAt_levelPrimitive (K : Set ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (levelPrimitive K n) (levelBump K n x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_levelBump K n).intervalIntegrable 0 x)
    ((continuous_levelBump K n).stronglyMeasurableAtFilter _ _)
    (continuous_levelBump K n).continuousAt

private lemma deriv_levelPrimitive (K : Set ℝ) (n : ℕ) :
    deriv (levelPrimitive K n) = levelBump K n := by
  funext x
  exact (hasDerivAt_levelPrimitive K n x).deriv

private lemma contDiff_levelPrimitive (K : Set ℝ) (n : ℕ) :
    ContDiff ℝ 1 (levelPrimitive K n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_levelPrimitive K n x).differentiableAt, ?_⟩
  rw [deriv_levelPrimitive]
  exact continuous_levelBump K n

private lemma abs_deriv_levelPrimitive_le (K : Set ℝ) (n : ℕ) (x : ℝ) :
    |deriv (levelPrimitive K n) x| ≤ 1 := by
  rw [deriv_levelPrimitive]
  rw [abs_of_nonneg (levelBump_nonneg K n x)]
  exact levelBump_le_one K n x

private lemma norm_levelPrimitive_le_integral {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) (x : ℝ) : ‖levelPrimitive K n x‖ ≤ ∫ t, levelBump K n t := by
  change ‖∫ t in 0..x, levelBump K n t‖ ≤ ∫ t, levelBump K n t
  calc
    ‖∫ t in 0..x, levelBump K n t‖ ≤ ∫ t in Set.uIoc 0 x, ‖levelBump K n t‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ = ∫ t in Set.uIoc 0 x, levelBump K n t := by
      apply integral_congr_ae
      filter_upwards with t
      exact Real.norm_of_nonneg (levelBump_nonneg K n t)
    _ ≤ ∫ t, levelBump K n t := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun t ↦ levelBump_nonneg K n t) (integrable_levelBump hK hne n)

private lemma levelBump_le_zero_index (K : Set ℝ) (n : ℕ) (x : ℝ) :
    levelBump K n x ≤ levelBump K 0 x := by
  apply max_le_max (le_refl 0)
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hd : 0 ≤ Metric.infDist x K := Metric.infDist_nonneg
  have hm := mul_le_mul_of_nonneg_right hn hd
  norm_num at hm ⊢
  linarith

private lemma tendsto_levelBump {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (x : ℝ) :
    Tendsto (fun n ↦ levelBump K n x) atTop (𝓝 (K.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ K
  · simp only [Set.indicator_of_mem hx]
    have heq : (fun n ↦ levelBump K n x) = fun _ ↦ (1 : ℝ) := by
      funext n
      exact levelBump_eq_one_of_mem hx n
    rw [heq]
    exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem hx]
    have hd : 0 < Metric.infDist x K := (hK.isClosed.notMem_iff_infDist_pos hne).1 hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x K)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlarge : 1 < ((n : ℝ) + 1) * Metric.infDist x K := by
      have hN' : 1 < (N : ℝ) * Metric.infDist x K := (div_lt_iff₀ hd).1 hN
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    simp only [levelBump]
    symm
    apply max_eq_left
    linarith

private lemma tendsto_integral_levelBump {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (hvol : volume K = 0) : Tendsto (fun n ↦ ∫ x, levelBump K n x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ∫ x, levelBump K n x) atTop
      (𝓝 (∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x)) := by
    apply tendsto_integral_of_dominated_convergence (levelBump K 0)
    · intro n
      exact (continuous_levelBump K n).aestronglyMeasurable
    · exact integrable_levelBump hK hne 0
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (levelBump_nonneg K n x)]
      exact levelBump_le_zero_index K n x
    · filter_upwards with x
      exact tendsto_levelBump hK hne x
  have hzero : (∫ x, K.indicator (fun _ ↦ (1 : ℝ)) x) = 0 := by
    rw [integral_indicator hK.isClosed.measurableSet]
    simp [Measure.real, hvol]
  rwa [hzero] at hlim

private lemma partialDeriv_fin_one_comp {G : ℝ → ℝ} (hG : Differentiable ℝ G)
    (z : Fin 1 → ℝ) (i : Fin 1) :
    partialDeriv i (fun y : Fin 1 → ℝ ↦ G (y 0)) z = deriv G (z 0) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [(Kallenberg.Internal.StochasticCalculus.partialDeriv_spec (f := fun y : Fin 1 → ℝ ↦ G (y 0))).1 z 0
    ((hG.differentiableAt).comp z (differentiable_apply (𝕜 := ℝ) 0).differentiableAt)]
  congr 1

private lemma smoothCylinderDerivative_comp_real {Ω : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {ξ : Ω → ℝ} {U : Ω → H}
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) {C : ℝ} (hC : ∀ x, |deriv G x| ≤ C)
    (h : IsSmoothCylinderDerivative ζ ξ U) :
    IsSmoothCylinderDerivative ζ (fun w ↦ G (ξ w)) (fun w ↦ deriv G (ξ w) • U w) := by
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ G (z 0)
  have hf : ContDiff ℝ 1 f := hG.fun_comp (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0)
  have hb : ∃ D : ℝ, ∀ i z, ‖partialDeriv i f z‖ ≤ D := by
    refine ⟨C, fun i z ↦ ?_⟩
    rw [partialDeriv_fin_one_comp hG.differentiable_one z i, Real.norm_eq_abs]
    exact hC (z 0)
  have hc := CylinderComposition.compose (X := ![ξ]) (U := ![U]) (f := f) hf hb
    (fun i ↦ by fin_cases i; exact h)
  convert hc using 1
  · ext w
    rfl
  · ext w
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [partialDeriv_fin_one_comp hG.differentiable_one]
    rfl

private lemma tendsto_eLpNorm_one_mul_inner {Ω : Type*} {H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsFiniteMeasure P]
    {q : ℕ → Ω → ℝ} {q₀ : Ω → ℝ} {Us : ℕ → Ω → H} {U : Ω → H} (h : H) {C : ℝ}
    (hq : ∀ n, AEStronglyMeasurable (q n) P) (hq₀ : AEStronglyMeasurable q₀ P)
    (hqC : ∀ n, ∀ᵐ w ∂P, ‖q n w‖ ≤ C) (hq₀C : ∀ᵐ w ∂P, ‖q₀ w‖ ≤ C)
    (hqlim : ∀ᵐ w ∂P, Tendsto (fun n ↦ q n w) atTop (𝓝 (q₀ w)))
    (hUs : ∀ n, MemLp (Us n) 1 P) (hU : MemLp U 1 P)
    (hUlim : Tendsto (fun n ↦ eLpNorm (Us n - U) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun w ↦ q n w * inner ℝ (Us n w) h) -
      (fun w ↦ q₀ w * inner ℝ (U w) h)) 1 P) atTop (𝓝 0) := by
  have hnonneg (f : Ω → ℝ) : (0 : ℝ≥0∞) ≤ eLpNorm f 1 P := bot_le
  have hdiff (n : ℕ) : MemLp (Us n - U) 1 P := (hUs n).sub hU
  have hinner_diff_bound (n : ℕ) : eLpNorm (fun w ↦ inner ℝ ((Us n - U) w) h) 1 P ≤
      ‖h‖ₑ * eLpNorm (Us n - U) 1 P := by
    calc
      eLpNorm (fun w ↦ inner ℝ ((Us n - U) w) h) 1 P ≤
          eLpNorm (fun w ↦ ‖h‖ * ‖(Us n - U) w‖) 1 P := by
        apply eLpNorm_mono_ae_real ((hdiff n).aestronglyMeasurable.inner aestronglyMeasurable_const)
        filter_upwards with w
        exact (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
      _ = ‖h‖ₑ * eLpNorm (Us n - U) 1 P := by
        have he := eLpNorm_const_smul (‖h‖ : ℝ) (fun w ↦ ‖(Us n - U) w‖) 1 P
        change eLpNorm ((‖h‖ : ℝ) • (fun w ↦ ‖(Us n - U) w‖)) 1 P = _
        rw [he, eLpNorm_norm _ (hdiff n).aestronglyMeasurable, enorm_norm]
  have hinner_diff_lim : Tendsto (fun n ↦ eLpNorm (fun w ↦ inner ℝ ((Us n - U) w) h) 1 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ hnonneg _) hinner_diff_bound
    simpa using (ENNReal.Tendsto.const_mul hUlim (a := ‖h‖ₑ) (Or.inr (by simp)))
  have hfirst_bound (n : ℕ) : eLpNorm (fun w ↦ q n w * inner ℝ ((Us n - U) w) h) 1 P ≤
      ENNReal.ofReal C * eLpNorm (fun w ↦ inner ℝ ((Us n - U) w) h) 1 P := by
    calc
      eLpNorm (fun w ↦ q n w * inner ℝ ((Us n - U) w) h) 1 P =
          eLpNorm ((q n) • fun w ↦ inner ℝ ((Us n - U) w) h) 1 P := rfl
      _ ≤ eLpNorm (q n) ∞ P * eLpNorm (fun w ↦ inner ℝ ((Us n - U) w) h) 1 P :=
        eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 1 (hq n)
      _ ≤ ENNReal.ofReal C * eLpNorm (fun w ↦ inner ℝ ((Us n - U) w) h) 1 P := by
        gcongr
        rw [eLpNorm_exponent_top (hq n)]
        exact eLpNormEssSup_le_of_ae_bound (hqC n)
  have hfirst : Tendsto (fun n ↦ eLpNorm (fun w ↦ q n w * inner ℝ ((Us n - U) w) h) 1 P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ hnonneg _) hfirst_bound
    simpa using (ENNReal.Tendsto.const_mul hinner_diff_lim (a := ENNReal.ofReal C) (Or.inr (by simp)))
  have hsecond : Tendsto (fun n ↦ eLpNorm (fun w ↦ (q n w - q₀ w) * inner ℝ (U w) h) 1 P)
      atTop (𝓝 0) := by
    have hmajor : MemLp (fun w ↦ (2 * C) * |inner ℝ (U w) h|) 1 P := by
      simpa only [Real.norm_eq_abs] using (hU.inner_const (𝕜 := ℝ) h).norm.const_mul (2 * C)
    have hd := GraphLimits.dominated (p := (1 : ℝ≥0∞)) (x := fun _ ↦ (0 : ℝ))
      (X := fun n w ↦ (q n w - q₀ w) * inner ℝ (U w) h)
      (B := fun w ↦ (2 * C) * |inner ℝ (U w) h|) le_rfl ENNReal.one_ne_top
      (fun n ↦ ((hq n).sub hq₀).mul (hU.inner_const (𝕜 := ℝ) h).aestronglyMeasurable) hmajor
      (fun n ↦ ?_) ?_
    · simpa only [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, sub_zero] using hd
    · filter_upwards [hqC n, hq₀C] with w hwn hw₀
      simp only [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc
        |q n w - q₀ w| ≤ |q n w| + |q₀ w| := abs_sub _ _
        _ ≤ C + C := add_le_add (by simpa [Real.norm_eq_abs] using hwn)
          (by simpa [Real.norm_eq_abs] using hw₀)
        _ = 2 * C := by ring
    · filter_upwards [hqlim] with w hw
      have hw' := (hw.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ q₀ w) atTop (𝓝 _))).mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ inner ℝ (U w) h) atTop (𝓝 _))
      simpa using hw'
  have hdecomp (n : ℕ) : (fun w ↦ q n w * inner ℝ (Us n w) h - q₀ w * inner ℝ (U w) h) =
      (fun w ↦ q n w * inner ℝ ((Us n - U) w) h) +
        (fun w ↦ (q n w - q₀ w) * inner ℝ (U w) h) := by
    funext w
    simp only [Pi.sub_apply, Pi.add_apply, inner_sub_left]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n ↦ hnonneg _) (fun n ↦ calc
      eLpNorm ((fun w ↦ q n w * inner ℝ (Us n w) h) -
        (fun w ↦ q₀ w * inner ℝ (U w) h)) 1 P =
          eLpNorm ((fun w ↦ q n w * inner ℝ ((Us n - U) w) h) +
            (fun w ↦ (q n w - q₀ w) * inner ℝ (U w) h)) 1 P := by
        apply congrArg (fun f : Ω → ℝ ↦ eLpNorm f 1 P)
        exact hdecomp n
      _ ≤ _ := eLpNorm_add_le le_rfl)
  simpa using hfirst.add hsecond

private lemma tendsto_integral_mul_inner {Ω : Type*} {H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsFiniteMeasure P]
    {q : ℕ → Ω → ℝ} {q₀ : Ω → ℝ} {Us : ℕ → Ω → H} {U : Ω → H} (h : H) {C : ℝ}
    (hq : ∀ n, AEStronglyMeasurable (q n) P) (hq₀ : AEStronglyMeasurable q₀ P)
    (hqC : ∀ n, ∀ᵐ w ∂P, ‖q n w‖ ≤ C) (hq₀C : ∀ᵐ w ∂P, ‖q₀ w‖ ≤ C)
    (hqlim : ∀ᵐ w ∂P, Tendsto (fun n ↦ q n w) atTop (𝓝 (q₀ w)))
    (hUs : ∀ n, MemLp (Us n) 1 P) (hU : MemLp U 1 P)
    (hUlim : Tendsto (fun n ↦ eLpNorm (Us n - U) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ w, q n w * inner ℝ (Us n w) h ∂P) atTop
      (𝓝 (∫ w, q₀ w * inner ℝ (U w) h ∂P)) := by
  apply tendsto_integral_of_L1'
  · filter_upwards with n
    exact (((hUs n).inner_const (𝕜 := ℝ) h).integrable le_rfl).bdd_mul (hq n) (hqC n)
  · exact tendsto_eLpNorm_one_mul_inner h hq hq₀ hqC hq₀C hqlim hUs hU hUlim

private lemma tendsto_integral_bounded_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ → Ω → ℝ} {q₀ g : Ω → ℝ} {C : ℝ}
    (hq : ∀ n, AEStronglyMeasurable (q n) P) (hqC : ∀ n, ∀ᵐ w ∂P, ‖q n w‖ ≤ C)
    (hg : Integrable g P) (hqlim : ∀ᵐ w ∂P, Tendsto (fun n ↦ q n w) atTop (𝓝 (q₀ w))) :
    Tendsto (fun n ↦ ∫ w, q n w * g w ∂P) atTop (𝓝 (∫ w, q₀ w * g w ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun w ↦ C * |g w|)
  · intro n
    exact (hq n).mul hg.aestronglyMeasurable
  · exact hg.norm.const_mul C
  · intro n
    filter_upwards [hqC n] with w hw
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hw) (abs_nonneg _)
  · filter_upwards [hqlim] with w hw
    exact hw.mul tendsto_const_nhds

private lemma integral_levelBump_test {Ω : Type*} {H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 1 ξ U) {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (n : ℕ) {β : Ω → ℝ} {V : Ω → H}
    (hV : IsSmoothCylinderDerivative ζ β V) {B : ℝ} (hB : ∀ w, ‖β w‖ ≤ B) (h : H) :
    (∫ w, β w * levelBump K n (ξ w) * inner ℝ (U w) h ∂P) =
      (∫ w, levelPrimitive K n (ξ w) * (β w * ζ h w) ∂P) -
        ∫ w, levelPrimitive K n (ξ w) * inner ℝ (V w) h ∂P := by
  rcases hξ with ⟨hξmem, hUmem, ξs, Us, hS, hξlim, hUlim⟩
  have hsmooth (j : ℕ) := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
    hζ (p := (1 : ℝ≥0∞)) ENNReal.one_ne_top (hS j)
  have hVmem := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
    hζ (p := (1 : ℝ≥0∞)) ENNReal.one_ne_top hV
  have hζmem : MemLp (ζ h) 1 P := (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp
    (by norm_num)
  have hβmeas : AEStronglyMeasurable β P := hVmem.1.1.aestronglyMeasurable
  have hβbound : ∀ᵐ w ∂P, ‖β w‖ ≤ |B| := Filter.Eventually.of_forall fun w ↦
    (hB w).trans (le_abs_self B)
  have htm : TendstoInMeasure P ξs atTop ξ := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := (1 : ℝ≥0∞)) (by norm_num)
    have heq : (fun n ↦ eLpNorm (ξs n - ξ) 1 P) =
        (fun n ↦ eLpNorm (fun w ↦ ξs n w - ξ w) 1 P) := by
      funext n
      apply congrArg (fun f : Ω → ℝ ↦ eLpNorm f 1 P)
      funext w
      rfl
    rw [heq]
    exact hξlim
  obtain ⟨φ, hφ, hφae⟩ := htm.exists_seq_tendsto_ae
  let q : ℕ → Ω → ℝ := fun j w ↦ β w * levelBump K n (ξs (φ j) w)
  let q₀ : Ω → ℝ := fun w ↦ β w * levelBump K n (ξ w)
  have hq (j : ℕ) : AEStronglyMeasurable (q j) P := by
    exact hβmeas.mul ((continuous_levelBump K n).comp_aestronglyMeasurable
      (hsmooth (φ j)).1.1.aestronglyMeasurable)
  have hq₀ : AEStronglyMeasurable q₀ P := hβmeas.mul
    ((continuous_levelBump K n).comp_aestronglyMeasurable hξmem.1.aestronglyMeasurable)
  have hqC (j : ℕ) : ∀ᵐ w ∂P, ‖q j w‖ ≤ |B| := by
    filter_upwards with w
    simp only [q, norm_mul, Real.norm_eq_abs, abs_of_nonneg (levelBump_nonneg K n (ξs (φ j) w))]
    calc
      ‖β w‖ * levelBump K n (ξs (φ j) w) ≤ |B| * 1 :=
        mul_le_mul ((hB w).trans (le_abs_self B)) (levelBump_le_one K n _)
          (levelBump_nonneg K n _) (abs_nonneg B)
      _ = |B| := mul_one _
  have hq₀C : ∀ᵐ w ∂P, ‖q₀ w‖ ≤ |B| := by
    filter_upwards with w
    simp only [q₀, norm_mul, Real.norm_eq_abs, abs_of_nonneg (levelBump_nonneg K n (ξ w))]
    calc
      ‖β w‖ * levelBump K n (ξ w) ≤ |B| * 1 :=
        mul_le_mul ((hB w).trans (le_abs_self B)) (levelBump_le_one K n _)
          (levelBump_nonneg K n _) (abs_nonneg B)
      _ = |B| := mul_one _
  have hqlim : ∀ᵐ w ∂P, Tendsto (fun j ↦ q j w) atTop (𝓝 (q₀ w)) := by
    filter_upwards [hφae] with w hw
    exact tendsto_const_nhds.mul ((continuous_levelBump K n).continuousAt.tendsto.comp hw)
  have hleft : Tendsto (fun j ↦ ∫ w, q j w * inner ℝ (Us (φ j) w) h ∂P) atTop
      (𝓝 (∫ w, q₀ w * inner ℝ (U w) h ∂P)) := by
    apply tendsto_integral_mul_inner h hq hq₀ hqC hq₀C hqlim
      (fun j ↦ (hsmooth (φ j)).2.1.1) hUmem.1
    exact hUlim.comp hφ.tendsto_atTop
  let r : ℕ → Ω → ℝ := fun j w ↦ levelPrimitive K n (ξs (φ j) w)
  let r₀ : Ω → ℝ := fun w ↦ levelPrimitive K n (ξ w)
  have hr (j : ℕ) : AEStronglyMeasurable (r j) P :=
    (contDiff_levelPrimitive K n).continuous.comp_aestronglyMeasurable
      (hsmooth (φ j)).1.1.aestronglyMeasurable
  have hrC (j : ℕ) : ∀ᵐ w ∂P, ‖r j w‖ ≤ ∫ x, levelBump K n x :=
    Filter.Eventually.of_forall fun w ↦ norm_levelPrimitive_le_integral hK hne n _
  have hrlim : ∀ᵐ w ∂P, Tendsto (fun j ↦ r j w) atTop (𝓝 (r₀ w)) := by
    filter_upwards [hφae] with w hw
    exact (contDiff_levelPrimitive K n).continuous.continuousAt.tendsto.comp hw
  have hβζ : Integrable (fun w ↦ β w * ζ h w) P :=
    (hζmem.integrable le_rfl).bdd_mul hβmeas hβbound
  have hVinner : Integrable (fun w ↦ inner ℝ (V w) h) P :=
    (hVmem.2.1.1.inner_const (𝕜 := ℝ) h).integrable le_rfl
  have hR₁ : Tendsto (fun j ↦ ∫ w, r j w * (β w * ζ h w) ∂P) atTop
      (𝓝 (∫ w, r₀ w * (β w * ζ h w) ∂P)) := by
    apply tendsto_integral_bounded_mul hr hrC hβζ hrlim
  have hR₂ : Tendsto (fun j ↦ ∫ w, r j w * inner ℝ (V w) h ∂P) atTop
      (𝓝 (∫ w, r₀ w * inner ℝ (V w) h ∂P)) := by
    apply tendsto_integral_bounded_mul hr hrC hVinner hrlim
  have hcomp (j : ℕ) : IsSmoothCylinderDerivative ζ (fun w ↦ levelPrimitive K n (ξs (φ j) w))
      (fun w ↦ levelBump K n (ξs (φ j) w) • Us (φ j) w) := by
    have hc := smoothCylinderDerivative_comp_real (contDiff_levelPrimitive K n)
      (abs_deriv_levelPrimitive_le K n) (hS (φ j))
    rwa [deriv_levelPrimitive] at hc
  have hstein (j : ℕ) : (∫ w, q j w * inner ℝ (Us (φ j) w) h ∂P) =
      (∫ w, r j w * (β w * ζ h w) ∂P) - ∫ w, r j w * inner ℝ (V w) h ∂P := by
    have hs := integral_mul_smoothCylinderDerivative hζ (hcomp j) hV h
    simp only [real_inner_smul_left] at hs
    calc
      (∫ w, q j w * inner ℝ (Us (φ j) w) h ∂P) =
          ∫ w, β w * inner ℝ (levelBump K n (ξs (φ j) w) • Us (φ j) w) h ∂P := by
        apply integral_congr_ae
        filter_upwards with w
        simp only [q, real_inner_smul_left]
        ring
      _ = (∫ w, levelPrimitive K n (ξs (φ j) w) * β w * ζ h w ∂P) -
          ∫ w, levelPrimitive K n (ξs (φ j) w) * inner ℝ (V w) h ∂P := by
        simp only [real_inner_smul_left]
        linarith
      _ = (∫ w, r j w * (β w * ζ h w) ∂P) - ∫ w, r j w * inner ℝ (V w) h ∂P := by
        congr 1
        apply integral_congr_ae
        filter_upwards with w
        simp only [r]
        ring
  have hright : Tendsto (fun j ↦ ∫ w, q j w * inner ℝ (Us (φ j) w) h ∂P) atTop
      (𝓝 ((∫ w, r₀ w * (β w * ζ h w) ∂P) - ∫ w, r₀ w * inner ℝ (V w) h ∂P)) := by
    apply (hR₁.sub hR₂).congr'
    filter_upwards with j
    exact (hstein j).symm
  exact tendsto_nhds_unique hleft hright

private lemma integral_indicator_test {Ω : Type*} {H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) {ξ : Ω → ℝ} {U : Ω → H}
    (hξ : HasMalliavinDerivative ζ P 1 ξ U) {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (hvol : volume K = 0) {β : Ω → ℝ} {V : Ω → H}
    (hV : IsSmoothCylinderDerivative ζ β V) {B : ℝ} (hB : ∀ w, ‖β w‖ ≤ B) (h : H) :
    (∫ w, β w * K.indicator (fun _ ↦ (1 : ℝ)) (ξ w) * inner ℝ (U w) h ∂P) = 0 := by
  have hVmem := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
    hζ (p := (1 : ℝ≥0∞)) ENNReal.one_ne_top hV
  have hζmem : MemLp (ζ h) 1 P := (hζ.isGaussianProcess.hasGaussianLaw_eval h).memLp
    (by norm_num)
  have hβmeas : AEStronglyMeasurable β P := hVmem.1.1.aestronglyMeasurable
  have hβbound : ∀ᵐ w ∂P, ‖β w‖ ≤ |B| := Filter.Eventually.of_forall fun w ↦
    (hB w).trans (le_abs_self B)
  let q : ℕ → Ω → ℝ := fun n w ↦ β w * levelBump K n (ξ w)
  let q₀ : Ω → ℝ := fun w ↦ β w * K.indicator (fun _ ↦ (1 : ℝ)) (ξ w)
  have hq (n : ℕ) : AEStronglyMeasurable (q n) P := hβmeas.mul
    ((continuous_levelBump K n).comp_aestronglyMeasurable hξ.1.1.aestronglyMeasurable)
  have hqC (n : ℕ) : ∀ᵐ w ∂P, ‖q n w‖ ≤ |B| := by
    filter_upwards with w
    simp only [q, norm_mul, Real.norm_eq_abs, abs_of_nonneg (levelBump_nonneg K n (ξ w))]
    calc
      ‖β w‖ * levelBump K n (ξ w) ≤ |B| * 1 :=
        mul_le_mul ((hB w).trans (le_abs_self B)) (levelBump_le_one K n _)
          (levelBump_nonneg K n _) (abs_nonneg B)
      _ = |B| := mul_one _
  have hqlim : ∀ᵐ w ∂P, Tendsto (fun n ↦ q n w) atTop (𝓝 (q₀ w)) := by
    filter_upwards with w
    exact tendsto_const_nhds.mul (tendsto_levelBump hK hne (ξ w))
  have hleft : Tendsto (fun n ↦ ∫ w, q n w * inner ℝ (U w) h ∂P) atTop
      (𝓝 (∫ w, q₀ w * inner ℝ (U w) h ∂P)) := by
    apply tendsto_integral_bounded_mul hq hqC
      ((hξ.2.1.1.inner_const (𝕜 := ℝ) h).integrable le_rfl) hqlim
  have hβζ : Integrable (fun w ↦ β w * ζ h w) P :=
    (hζmem.integrable le_rfl).bdd_mul hβmeas hβbound
  have hVinner : Integrable (fun w ↦ inner ℝ (V w) h) P :=
    (hVmem.2.1.1.inner_const (𝕜 := ℝ) h).integrable le_rfl
  have hint_le (n : ℕ) : (∫ x, levelBump K n x) ≤ ∫ x, levelBump K 0 x :=
    integral_mono_ae (integrable_levelBump hK hne n) (integrable_levelBump hK hne 0)
      (Filter.Eventually.of_forall fun x ↦ levelBump_le_zero_index K n x)
  have hprimlim (w : Ω) : Tendsto (fun n ↦ levelPrimitive K n (ξ w)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ norm_levelPrimitive_le_integral hK hne n _)
    exact tendsto_integral_levelBump hK hne hvol
  have hr (n : ℕ) : AEStronglyMeasurable (fun w ↦ levelPrimitive K n (ξ w)) P :=
    (contDiff_levelPrimitive K n).continuous.comp_aestronglyMeasurable hξ.1.1.aestronglyMeasurable
  have hrC (n : ℕ) : ∀ᵐ w ∂P, ‖levelPrimitive K n (ξ w)‖ ≤ ∫ x, levelBump K 0 x := by
    filter_upwards with w
    exact (norm_levelPrimitive_le_integral hK hne n _).trans (hint_le n)
  have hrzero : ∀ᵐ w ∂P, Tendsto (fun n ↦ levelPrimitive K n (ξ w)) atTop (𝓝 0) :=
    Filter.Eventually.of_forall hprimlim
  have hR₁ : Tendsto (fun n ↦ ∫ w, levelPrimitive K n (ξ w) * (β w * ζ h w) ∂P)
      atTop (𝓝 0) := by
    have ht := tendsto_integral_bounded_mul (q₀ := fun _ ↦ (0 : ℝ)) hr hrC hβζ hrzero
    simpa using ht
  have hR₂ : Tendsto (fun n ↦ ∫ w, levelPrimitive K n (ξ w) * inner ℝ (V w) h ∂P)
      atTop (𝓝 0) := by
    have ht := tendsto_integral_bounded_mul (q₀ := fun _ ↦ (0 : ℝ)) hr hrC hVinner hrzero
    simpa using ht
  have htest (n : ℕ) := integral_levelBump_test hζ hξ hK hne n hV hB h
  have hright : Tendsto (fun n ↦ ∫ w, q n w * inner ℝ (U w) h ∂P) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (∫ w, levelPrimitive K n (ξ w) * (β w * ζ h w) ∂P) -
        ∫ w, levelPrimitive K n (ξ w) * inner ℝ (V w) h ∂P) atTop (𝓝 0) := by
      simpa using hR₁.sub hR₂
    apply hsub.congr'
    filter_upwards with n
    exact (htest n).symm
  exact tendsto_nhds_unique hleft hright

private noncomputable def clipUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

private lemma continuous_clipUnit : Continuous clipUnit := by
  apply Continuous.max continuous_const
  exact continuous_const.min continuous_id

private lemma clipUnit_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : clipUnit x = -1 := by
  rw [clipUnit, min_eq_right (show x ≤ 1 by linarith)]
  exact max_eq_left hx

private lemma clipUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clipUnit x = 1 := by
  rw [clipUnit, min_eq_left hx]
  simp

private lemma clipUnit_of_mem {x : ℝ} (hxl : -1 ≤ x) (hxu : x ≤ 1) : clipUnit x = x := by
  rw [clipUnit, min_eq_right hxu]
  exact max_eq_right hxl

private lemma abs_clipUnit_le (x : ℝ) : |clipUnit x| ≤ 1 := by
  rcases le_total x (-1) with hx | hx
  · rw [clipUnit_of_le_neg_one hx]
    norm_num
  · rcases le_total 1 x with hx' | hx'
    · rw [clipUnit_of_one_le hx']
      norm_num
    · rw [clipUnit_of_mem hx hx']
      rw [abs_le]
      exact ⟨hx, hx'⟩

private lemma clipUnit_mul_self_nonneg (x : ℝ) : 0 ≤ clipUnit x * x := by
  rcases le_total x (-1) with hx | hx
  · rw [clipUnit_of_le_neg_one hx]
    nlinarith
  · rcases le_total 1 x with hx' | hx'
    · rw [clipUnit_of_one_le hx']
      nlinarith
    · rw [clipUnit_of_mem hx hx']
      exact mul_self_nonneg x

private lemma clipUnit_eq_zero_iff (x : ℝ) : clipUnit x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rcases le_total x (-1) with hx1 | hx1
    · rw [clipUnit_of_le_neg_one hx1] at hx
      norm_num at hx
    · rcases le_total 1 x with hx2 | hx2
      · rw [clipUnit_of_one_le hx2] at hx
        norm_num at hx
      · rwa [clipUnit_of_mem hx1 hx2] at hx
  · rintro rfl
    exact clipUnit_of_mem (by norm_num) (by norm_num)

private lemma exists_smoothCylinder_tendsto_of_abs_le_one {Ω : Type*} {H : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hζm : ∀ h, Measurable (ζ h)) {F : Ω → ℝ}
    (hF : MemGaussianLp ζ F 2 P) (hFone : ∀ w, |F w| ≤ 1) :
    ∃ β : ℕ → Ω → ℝ,
      (∀ k, ∃ V : Ω → H, IsSmoothCylinderDerivative ζ (β k) V) ∧
      (∃ D : ℝ, ∀ k w, ‖β k w‖ ≤ D) ∧
      ∀ᵐ w ∂P, Tendsto (fun k ↦ β k w) atTop (𝓝 (F w)) := by
  classical
  let T : Ω → (H → ℝ) := fun w h ↦ ζ h w
  let μ : Measure (H → ℝ) := P.map T
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  obtain ⟨F', _hF'meas, hF'mem, hFae⟩ := GraphLimits.factor hζm hF
  have happrox (k : ℕ) : ∃ (d : ℕ) (a : Fin d → H) (g : (Fin d → ℝ) → ℝ),
      HasCompactSupport g ∧ ContDiff ℝ 1 g ∧
        eLpNorm (fun z ↦ g (fun j ↦ z (a j)) - F' z) 2 μ < (2 : ℝ≥0∞)⁻¹ ^ k := by
    exact CylinderDensity.dense (by norm_num) (by norm_num) hF'mem (ENNReal.pow_pos (by simp) _)
  choose d a g hgc hgd hg using happrox
  have hnormlim : Tendsto (fun k ↦ eLpNorm (fun z ↦ g k (fun j ↦ z (a k j)) - F' z) 2 μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
      (fun k ↦ bot_le) (fun k ↦ (hg k).le)
  have htm : TendstoInMeasure μ (fun k z ↦ g k (fun j ↦ z (a k j))) atTop F' := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num)
    have heq : (fun k ↦ eLpNorm ((fun z ↦ g k (fun j ↦ z (a k j))) - F') 2 μ) =
        (fun k ↦ eLpNorm (fun z ↦ g k (fun j ↦ z (a k j)) - F' z) 2 μ) := by
      funext k
      apply congrArg (fun f : (H → ℝ) → ℝ ↦ eLpNorm f 2 μ)
      funext z
      rfl
    rw [heq]
    exact hnormlim
  obtain ⟨φ, _hφ, hφae⟩ := htm.exists_seq_tendsto_ae
  have hφP : ∀ᵐ w ∂P, Tendsto (fun k ↦ g (φ k) (fun j ↦ ζ (a (φ k) j) w)) atTop
      (𝓝 (F' (T w))) := by
    exact ((Measurable.of_eval hζm).quasiMeasurePreserving P).ae hφae
  obtain ⟨c, C, _hC, hc⟩ := GaussianStein.cutoff
  have hczero : c 0 0 = 0 := ((hc 0).2.2.2 0 (by norm_num)).1
  have hcfix {x : ℝ} (hx : |x| ≤ 1) : c 0 x = x := ((hc 0).2.2.2 x (by simpa using hx)).1
  obtain ⟨D, hD⟩ := (hc 0).2.1.exists_bound_of_continuous (hc 0).1.continuous
  let β : ℕ → Ω → ℝ := fun k w ↦ c 0 (g (φ k) (fun j ↦ ζ (a (φ k) j) w))
  refine ⟨β, ?_, ⟨|D|, fun k w ↦ (hD _).trans (le_abs_self D)⟩, ?_⟩
  · intro k
    let f : (Fin (d (φ k)) → ℝ) → ℝ := c 0 ∘ g (φ k)
    have hf : ContDiff ℝ 1 f := (hc 0).1.comp (hgd (φ k))
    have hfc : HasCompactSupport f := (hgc (φ k)).comp_left hczero
    obtain ⟨E, hE⟩ := CylinderComposition.compactBound hfc hf
    let V : Ω → H := fun w ↦ ∑ i, partialDeriv i f (fun j ↦ ζ (a (φ k) j) w) • a (φ k) i
    refine ⟨V, ⟨d (φ k), a (φ k), f, hf, ⟨E, hE⟩, ?_, ?_⟩⟩
    · funext w
      rfl
    · rfl
  · filter_upwards [hφP, hFae] with w hw hFw
    have hlim := (hc 0).1.continuous.continuousAt.tendsto.comp hw
    change Tendsto (fun k ↦ c 0 (g (φ k) (fun j ↦ ζ (a (φ k) j) w))) atTop
      (𝓝 (c 0 (F' (T w)))) at hlim
    have hb : |F' (T w)| ≤ 1 := by
      rw [← hFw]
      exact hFone w
    rw [hFw]
    simpa only [β, hcfix hb, T] using hlim

private lemma directional_eq_zero {Ω : Type*} {H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} {U : Ω → H} (hξ : HasMalliavinDerivative ζ P 1 ξ U)
    {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (hvol : volume K = 0) (h : H) :
    ∀ᵐ w ∂P, K.indicator (fun _ ↦ (1 : ℝ)) (ξ w) * inner ℝ (U w) h = 0 := by
  let Z : Ω → ℝ := fun w ↦ K.indicator (fun _ ↦ (1 : ℝ)) (ξ w) * inner ℝ (U w) h
  let F : Ω → ℝ := fun w ↦ clipUnit (Z w)
  have hIproc : AEStronglyMeasurable[processMeasurableSpace ζ]
      (fun w ↦ K.indicator (fun _ ↦ (1 : ℝ)) (ξ w)) P := by
    have hrep : StronglyMeasurable[processMeasurableSpace ζ]
        ((K.indicator (fun _ ↦ (1 : ℝ))) ∘ hξ.1.2.mk ξ) :=
      (Measurable.indicator (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
        hK.isClosed.measurableSet).stronglyMeasurable.comp_measurable
        hξ.1.2.stronglyMeasurable_mk.measurable
    apply hrep.aestronglyMeasurable.congr
    filter_upwards [hξ.1.2.ae_eq_mk] with w hw
    simp only [Function.comp_apply, hw]
  have hImeas : AEStronglyMeasurable (fun w ↦ K.indicator (fun _ ↦ (1 : ℝ)) (ξ w)) P := by
    exact ((Measurable.indicator (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
          hK.isClosed.measurableSet).comp_aemeasurable
      hξ.1.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hIone : ∀ᵐ w ∂P, ‖K.indicator (fun _ ↦ (1 : ℝ)) (ξ w)‖ ≤ 1 := by
    filter_upwards with w
    by_cases hw : ξ w ∈ K <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hw]
  have hZproc : AEStronglyMeasurable[processMeasurableSpace ζ] Z P :=
    hIproc.mul (hξ.2.1.2.inner aestronglyMeasurable_const)
  have hZmeas : AEStronglyMeasurable Z P :=
    hImeas.mul ((hξ.2.1.1.inner_const (𝕜 := ℝ) h).aestronglyMeasurable)
  have hZint : Integrable Z P :=
    ((hξ.2.1.1.inner_const (𝕜 := ℝ) h).integrable le_rfl).bdd_mul hImeas hIone
  have hFproc : AEStronglyMeasurable[processMeasurableSpace ζ] F P :=
    continuous_clipUnit.comp_aestronglyMeasurable hZproc
  have hFmeas : AEStronglyMeasurable F P := continuous_clipUnit.comp_aestronglyMeasurable hZmeas
  have hFone : ∀ w, |F w| ≤ 1 := fun w ↦ abs_clipUnit_le (Z w)
  have hFmem : MemGaussianLp ζ F 2 P := by
    refine ⟨MemLp.of_bound hFmeas 1 ?_, hFproc⟩
    filter_upwards with w
    simpa only [Real.norm_eq_abs] using hFone w
  obtain ⟨β, hβS, ⟨D, hD⟩, hβlim⟩ := exists_smoothCylinder_tendsto_of_abs_le_one hζm hFmem hFone
  choose V hV using hβS
  have hD' : ∀ k w, ‖β k w‖ ≤ |D| := fun k w ↦ (hD k w).trans (le_abs_self D)
  have hβmem (k : ℕ) := hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
    hζ (p := (1 : ℝ≥0∞)) ENNReal.one_ne_top (hV k)
  have hconv : Tendsto (fun k ↦ ∫ w, β k w * Z w ∂P) atTop (𝓝 (∫ w, F w * Z w ∂P)) := by
    apply tendsto_integral_bounded_mul
      (fun k ↦ (hβmem k).1.1.aestronglyMeasurable)
      (fun k ↦ Filter.Eventually.of_forall (hD' k)) hZint hβlim
  have htest (k : ℕ) : (∫ w, β k w * Z w ∂P) = 0 := by
    simpa only [Z, mul_assoc] using integral_indicator_test hζ hξ hK hne hvol (hV k) (hD' k) h
  have hseq : (fun k ↦ ∫ w, β k w * Z w ∂P) = fun _ ↦ (0 : ℝ) := by
    funext k
    exact htest k
  rw [hseq] at hconv
  have hzero : (∫ w, F w * Z w ∂P) = 0 := tendsto_nhds_unique hconv tendsto_const_nhds
  have hFZint : Integrable (fun w ↦ F w * Z w) P := by
    apply hZint.bdd_mul hFmeas
    filter_upwards with w
    simpa only [Real.norm_eq_abs] using hFone w
  have hFZzero : (fun w ↦ F w * Z w) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun w ↦ clipUnit_mul_self_nonneg (Z w)) hFZint).1 hzero
  filter_upwards [hFZzero] with w hw
  change F w * Z w = 0 at hw
  rcases mul_eq_zero.mp hw with hFz | hZz
  · exact (clipUnit_eq_zero_iff (Z w)).1 hFz
  · exact hZz

/-- The `L¹` Malliavin derivative vanishes almost surely on every compact Lebesgue-null level set
of its scalar variable; used in the proof of [kallenberg2021], Theorem 21.22 (ii). -/
theorem NullLevels.compact {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} {U : Ω → H} (hξ : HasMalliavinDerivative ζ P 1 ξ U)
    {K : Set ℝ} (hK : IsCompact K) (hvol : volume K = 0) :
    ∀ᵐ w ∂P, ξ w ∈ K → U w = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hUproc : AEStronglyMeasurable[processMeasurableSpace ζ] U P := hξ.2.1.2
  obtain ⟨t, ht, htae⟩ : ∃ t : Set H, IsSeparable t ∧ ∀ᵐ w ∂P, U w ∈ t := by
    refine ⟨Set.range (hUproc.mk U), hUproc.stronglyMeasurable_mk.isSeparable_range, ?_⟩
    filter_upwards [hUproc.ae_eq_mk] with w hw
    simp [hw]
  obtain ⟨s, hst, hsc, hts⟩ := ht.exists_countable_dense_subset
  let : Countable s := hsc.to_subtype
  have hdir (h : H) := directional_eq_zero hζ hζm hξ hK hne hvol h
  have hsae : ∀ᵐ w ∂P, ∀ h : s, K.indicator (fun _ ↦ (1 : ℝ)) (ξ w) *
      inner ℝ (U w) (h : H) = 0 := by
    rw [ae_all_iff]
    intro h
    exact hdir h
  filter_upwards [htae, hsae] with w hwt hws
  intro hwK
  let S : Set H := {x | inner ℝ x (U w) = 0}
  have hSclosed : IsClosed S := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsS : s ⊆ S := by
    intro x hx
    have hxzero := hws ⟨x, hx⟩
    rw [Set.indicator_of_mem hwK] at hxzero
    change inner ℝ x (U w) = 0
    rw [real_inner_comm]
    simpa only [one_mul] using hxzero
  have hUS : U w ∈ S := closure_minimal hsS hSclosed (hts hwt)
  exact inner_self_eq_zero.mp hUS

end

/-- [kallenberg2021], Theorem 21.22 (ii): the `L¹` Malliavin derivative is local. In `H`-valued
form, its product-almost-everywhere conclusion is an almost-sure equality on the localization event.
-/
theorem hasMalliavinDerivative_eq_zero_on {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} {U : Ω → H} (hξ : HasMalliavinDerivative ζ P 1 ξ U)
    {A : Set Ω} (hA : MeasurableSet A) (hξ0 : ∀ᵐ ω ∂(P.restrict A), ξ ω = 0) :
    ∀ᵐ ω ∂(P.restrict A), U ω = 0 := by
  have hc := NullLevels.compact hζ hζm hξ
    (K := {(0 : ℝ)}) isCompact_singleton (by simp)
  rw [ae_restrict_iff' hA] at hξ0 ⊢
  filter_upwards [hc, hξ0] with w hw hzero
  intro hwA
  exact hw (by simp [hzero hwA])

end Kallenberg.Internal.MalliavinCalculus
