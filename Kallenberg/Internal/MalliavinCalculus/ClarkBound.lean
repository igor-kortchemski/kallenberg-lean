/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.MalliavinCalculus.ClarkOcone
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.StochasticCalculus.Inequalities
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral -- private filtration-completeness helper

/-! # Auxiliary results: Uniform moment estimate via the bracket

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`.

The moments of a stochastic integral at time one are bounded by those of its bracket, and the
moments of the bracket by the time integral of the moments of the integrand, by the Jensen
inequality on the unit interval. The constant depends on the exponent only. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

/-- Lebesgue measure on the unit interval is a probability measure. -/
private theorem isProbabilityMeasure_unit : IsProbabilityMeasure ν₁ := by
  refine ⟨?_⟩
  have h : Set.Iic (1 : ℝ≥0) = {0} ∪ Set.Ioc 0 1 := by
    rw [← Set.Icc_bot, bot_eq_zero, Set.singleton_union, Set.Ioc_insert_left zero_le_one]
  rw [Measure.restrict_apply_univ, h]
  refine le_antisymm ((measure_union_le _ _).trans ?_) (le_trans ?_ (measure_mono Set.subset_union_right))
  all_goals simp [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]

/-- The Jensen inequality for the square and a power at least two, for a probability measure. -/
private theorem lintegral_sq_rpow_le {α : Type*} {mα : MeasurableSpace α} {ν : Measure α} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 2 ≤ p) {f : α → ℝ} (hf : AEStronglyMeasurable f ν) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν) ^ (p / 2) ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  lift p to ℝ≥0 using zero_le_two.trans hp
  have hp' : (2 : ℝ≥0) ≤ p := by exact_mod_cast hp
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  have h2' : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν = eLpNorm f (2 : ℝ≥0) ν ^ (2 : ℝ) := by
    simpa using h2.symm
  rw [h2', ← ENNReal.rpow_mul, mul_div_cancel₀ _ (two_ne_zero' ℝ),
    ← eLpNorm_nnreal_pow_eq_lintegral (zero_lt_two.trans_le hp').ne' hf]
  exact ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.coe_le_coe.2 hp')) p.coe_nonneg

/-- For every real `p ≥ 2` there is a finite constant, valid for all probability spaces, such that
the `p`-th moment of the sum of a real constant `a` and of the value at time one of a stochastic
integral is at most the constant times the sum of `|a| ^ p` and of the time integral of the `p`-th
moments of the integrand. The bracket of the integrator is a deterministic clock dominated by
Lebesgue measure, and the integrand vanishes almost everywhere after time one. -/
theorem ClarkBound.bound (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m)
        [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ (q : ℝ≥0 → ℝ) (B V J : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (a : ℝ),
          Continuous q → Monotone q → pathMeasure q ≤ lebesgueNNReal → IsCovariation 𝓕 P B B (fun t _ ↦ q t) →
          IsStronglyProgressive 𝓕 V →
          (∀ᵐ x ∂((lebesgueNNReal.restrict (Set.Ioi (1 : ℝ≥0))).prod P), V x.1 x.2 = 0) →
          IsStochasticIntegral 𝓕 P B V J → ξ =ᵐ[P] (fun ω ↦ a + J 1 ω) →
            (∫⁻ ω, ‖ξ ω‖ₑ ^ p ∂P) ≤ C * (‖a‖ₑ ^ p +
              ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖V t ω‖ₑ ^ p ∂P ∂lebesgueNNReal) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  obtain ⟨c, -, hc⟩ := Kallenberg.exists_lintegral_totalSup_rpow_le.{u} hp0
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  have h2' : (2 : ℝ≥0∞) ^ (p - 1) ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  refine ⟨2 ^ (p - 1) * (1 + c), pos_iff_ne_zero.2 (mul_ne_zero h2' (by simp)),
    ENNReal.mul_ne_top h2 (by finiteness), ?_⟩
  intro Ω m P _ 𝓕 _ h𝓕 q B V J ξ a hqc hqm hq hB hV hV0 hJ hξ
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hν : IsProbabilityMeasure ν₁ := isProbabilityMeasure_unit
  have hVm : Measurable (Function.uncurry V) := IsStronglyProgressive.measurable_uncurry hV
  -- the tail of the integrand, path by path
  have htail : ∀ᵐ ω ∂P, ∀ᵐ t ∂(lebesgueNNReal.restrict (Set.Ioi (1 : ℝ≥0))), V t ω = 0 :=
    (Measure.ae_ae_comm (p := fun t ω ↦ V t ω = 0) (hVm (measurableSet_singleton 0))).1 (Measure.ae_ae_of_ae_prod hV0)
  -- the bracket, path by path
  have hJJ := Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hJ hJ hB
  have hspec := (Kallenberg.pathIntegral_spec (Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone hqm)
    hqc.isRightContinuous).2.2.2 hqm
  have hterm : ∀ᵐ ω ∂P, terminalValue (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) fun t _ ↦ q t) ω ≤
      ∫⁻ t, ‖V t ω‖ₑ ^ 2 ∂ν₁ := by
    filter_upwards [htail] with ω hω
    have h0 : ∫⁻ t, ‖V t ω‖ₑ ^ 2 ∂lebesgueNNReal = ∫⁻ t, ‖V t ω‖ₑ ^ 2 ∂ν₁ := by
      rw [← lintegral_add_compl _ (measurableSet_Iic (a := (1 : ℝ≥0))), Set.compl_Iic]
      have h1 : ∫⁻ t in Set.Ioi (1 : ℝ≥0), ‖V t ω‖ₑ ^ 2 ∂lebesgueNNReal = 0 := by
        rw [lintegral_congr_ae (g := 0) (by filter_upwards [hω] with t ht; simp [ht])]
        simp
      rw [h1, add_zero]
    rw [← h0]
    refine iSup_le fun t ↦ ?_
    calc ENNReal.ofReal (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) (fun t _ ↦ q t) t ω)
        = ENNReal.ofReal (∫ s in Set.Ioc 0 t, V s ω * V s ω ∂pathMeasure q) := by
          rw [← hspec.2]; rfl
      _ ≤ ‖∫ s in Set.Ioc 0 t, V s ω * V s ω ∂pathMeasure q‖ₑ := Real.ofReal_le_enorm _
      _ ≤ ∫⁻ s in Set.Ioc 0 t, ‖V s ω * V s ω‖ₑ ∂pathMeasure q := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ s, ‖V s ω * V s ω‖ₑ ∂lebesgueNNReal := lintegral_mono' (Measure.restrict_le_self.trans hq) le_rfl
      _ = ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal := by simp_rw [enorm_mul, sq]
  -- the moments of the integral
  have hJp : ∫⁻ ω, ‖J 1 ω‖ₑ ^ p ∂P ≤ c * ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖V t ω‖ₑ ^ p ∂P ∂lebesgueNNReal := by
    calc ∫⁻ ω, ‖J 1 ω‖ₑ ^ p ∂P ≤ ∫⁻ ω, totalSup J ω ^ p ∂P :=
          lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow (le_iSup (fun t ↦ ‖J t ω‖ₑ) 1) hp0.le
      _ ≤ c * ∫⁻ ω, terminalValue (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) fun t _ ↦ q t) ω ^ (p / 2) ∂P :=
          (hc Ω m P 𝓕 h𝓕 J _ hJ.isContinuousLocalMartingale hJ.zero hJJ).1
      _ ≤ c * ∫⁻ ω, ∫⁻ t, ‖V t ω‖ₑ ^ p ∂ν₁ ∂P := by
          refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
          filter_upwards [hterm] with ω hω
          exact (ENNReal.rpow_le_rpow hω (by positivity)).trans
            (lintegral_sq_rpow_le hp (hVm.comp measurable_prodMk_right).aestronglyMeasurable)
      _ = c * ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖V t ω‖ₑ ^ p ∂P ∂lebesgueNNReal := by
          rw [lintegral_lintegral_swap (f := fun t ω ↦ ‖V t ω‖ₑ ^ p) (hVm.enorm.pow_const p).aemeasurable]
  set I := ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖V t ω‖ₑ ^ p ∂P ∂lebesgueNNReal
  calc ∫⁻ ω, ‖ξ ω‖ₑ ^ p ∂P = ∫⁻ ω, ‖a + J 1 ω‖ₑ ^ p ∂P :=
        lintegral_congr_ae (by filter_upwards [hξ] with ω hω; rw [hω])
    _ ≤ ∫⁻ ω, 2 ^ (p - 1) * (‖a‖ₑ ^ p + ‖J 1 ω‖ₑ ^ p) ∂P := lintegral_mono fun ω ↦
        (ENNReal.rpow_le_rpow (enorm_add_le _ _) hp0.le).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_two.trans hp))
    _ = 2 ^ (p - 1) * (‖a‖ₑ ^ p + ∫⁻ ω, ‖J 1 ω‖ₑ ^ p ∂P) := by
        rw [lintegral_const_mul' _ _ h2, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 2 ^ (p - 1) * ((1 + c) * ‖a‖ₑ ^ p + (1 + c) * I) := by
        gcongr
        · exact le_mul_of_one_le_left' le_self_add
        · exact hJp.trans (by gcongr; exact le_add_self)
    _ = 2 ^ (p - 1) * (1 + c) * (‖a‖ₑ ^ p + I) := by ring

/-- The time integral over the unit interval of the `p`-th moments of a process does not increase if
its sections are replaced by conditional expectations, for almost every time. The moments may be
infinite, and `p ≥ 1`. -/
theorem ClarkBound.contract {p : ℝ} (hp : 1 ≤ p) {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {U V : ℝ≥0 → Ω → ℝ} (hU : ∀ᵐ t ∂ν₁, AEStronglyMeasurable (U t) P) (hV : ∀ᵐ t ∂ν₁, V t =ᵐ[P] P[U t | 𝓕 t]) :
    ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖V t ω‖ₑ ^ p ∂P ∂lebesgueNNReal ≤
      ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖U t ω‖ₑ ^ p ∂P ∂lebesgueNNReal := by
  lift p to ℝ≥0 using zero_le_one.trans hp
  have hp' : (1 : ℝ≥0) ≤ p := by exact_mod_cast hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp').ne'
  refine lintegral_mono_ae ?_
  filter_upwards [hU, hV] with t h1 h2
  have h3 : AEStronglyMeasurable (V t) P :=
    (stronglyMeasurable_condExp.mono (𝓕.le t)).aestronglyMeasurable.congr h2.symm
  rw [← eLpNorm_nnreal_pow_eq_lintegral hp0 h3, ← eLpNorm_nnreal_pow_eq_lintegral hp0 h1, eLpNorm_congr_ae h2]
  exact ENNReal.rpow_le_rpow (eLpNorm_condExp_le_eLpNorm _ (by exact_mod_cast hp')) p.coe_nonneg

/-- [kallenberg2021], Theorem 21.30 (ii): for every real `p ≥ 2` there is a finite constant,
depending on `p` alone and valid for all probability spaces and all variables, such that the `p`-th
moment is at most the constant times the sum of the `p`-th power of the absolute value of the mean
and of the time integral of the `p`-th moments of the derivative. The variable is measurable for the
completed Brownian σ-field at time one. The moments are extended nonnegative reals, so they may be
infinite. -/
theorem exists_lintegral_enorm_rpow_le_of_hasMalliavinDerivativeProcess
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω)
        [IsProbabilityMeasure P] (ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ)
        (B : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 m)
        (ξ : Ω → ℝ) (U : ℝ≥0 → Ω → ℝ),
        IsIsonormal ζ P → (∀ h, Measurable (ζ h)) → IsBrownianReal B P →
        (∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t)
          2 measurableSet_Ioc
          (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ))) →
        IsCompleteInducedFiltration 𝓕 P B → AEStronglyMeasurable[𝓕 1] ξ P →
        HasMalliavinDerivativeProcess ζ P ξ U →
          (∫⁻ ω, ‖ξ ω‖ₑ ^ p ∂P) ≤ C * (‖∫ ω, ξ ω ∂P‖ₑ ^ p +
            ∫⁻ t in Set.Iic (1 : ℝ≥0), ∫⁻ ω, ‖U t ω‖ₑ ^ p ∂P ∂lebesgueNNReal) := by
  obtain ⟨C, hC0, hC, hbound⟩ := ClarkBound.bound.{u} p hp
  refine ⟨C, hC0, hC, ?_⟩
  intro Ω m P _ ζ B 𝓕 ξ U hζ hζm hB hBζ h𝓕 hξ1 hξ
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨hcomp, hrc, hfil⟩ :=
    Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration hB h𝓕
  obtain ⟨V, J, hV, -, hJ, hξJ, hVU, hV0⟩ :=
    exists_isStochasticIntegral_condExp_of_hasMalliavinDerivativeProcess hζ hζm hB hBζ h𝓕 hξ1 hξ
  have hU : ∀ᵐ t ∂ν₁, AEStronglyMeasurable (U t) P := by
    obtain ⟨_, _, hUv⟩ := hξ
    exact ae_restrict_of_ae hUv.1.aestronglyMeasurable.prodMk_left
  refine (hbound Ω m P 𝓕 hcomp (fun t ↦ (t : ℝ)) B V J ξ (∫ ω, ξ ω ∂P) NNReal.continuous_coe NNReal.coe_mono
    Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal.le
    (Kallenberg.isCovariation_brownian hB hfil.hasIndepFutureIncrements).2 hV hV0 hJ hξJ).trans ?_
  exact mul_le_mul' le_rfl (add_le_add le_rfl (ClarkBound.contract (one_le_two.trans hp) hU hVU))

end Kallenberg.Internal.MalliavinCalculus
