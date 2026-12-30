/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: Brownian invariance for predictable integrands

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Invariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.StochasticCalculus
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- A function with finite `L²` integral with respect to `lebesgueNNReal` is in `L²`. -/
private lemma memLp_two_of_lintegral_enorm_sq_lt_top {f : ℝ≥0 → ℝ} (hf : Measurable f)
    (h : ∫⁻ r, ‖f r‖ₑ ^ (2 : ℕ) ∂lebesgueNNReal < ∞) : MemLp f 2 lebesgueNNReal := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨by fun_prop, ?_⟩
  have heq : (fun r => ‖f r ^ 2‖ₑ) = fun r => ‖f r‖ₑ ^ (2 : ℕ) := by
    funext r
    rw [Real.enorm_eq_ofReal_abs, abs_pow, Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_pow (abs_nonneg (f r))]
  show ∫⁻ r, ‖f r ^ 2‖ₑ ∂lebesgueNNReal < ∞
  rw [heq]
  exact h

/-- The open half-line `(0, ∞)` has full Lebesgue measure on `ℝ≥0`. -/
private lemma lebesgueNNReal_Ioi_zero_ae : Set.Ioi (0 : ℝ≥0) =ᵐ[lebesgueNNReal] Set.univ := by
  rw [ae_eq_univ]
  have h : (Set.Ioi (0 : ℝ≥0))ᶜ = ({0} : Set ℝ≥0) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_singleton_iff, not_lt]
    exact ⟨fun hx => le_antisymm hx bot_le, fun hx => by rw [hx]⟩
  rw [h]
  exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0

/-- The integrals over `(0, u]` of an integrable function on `ℝ≥0` tend to its integral over `ℝ≥0`.
-/
private lemma tendsto_setIntegral_Ioc_atTop {f : ℝ≥0 → ℝ}
    (hint : Integrable f lebesgueNNReal) :
    Tendsto (fun u : ℝ≥0 => ∫ r in Set.Ioc 0 u, f r ∂lebesgueNNReal) atTop
      (𝓝 (∫ r, f r ∂lebesgueNNReal)) := by
  have hset : (⋃ u : ℝ≥0, Set.Ioc 0 u) = Set.Ioi 0 := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨u, h0, hu⟩
      exact h0
    · intro hr
      exact ⟨r, hr, le_rfl⟩
  have h_int : IntegrableOn f (⋃ u : ℝ≥0, Set.Ioc 0 u) lebesgueNNReal := by
    rw [hset]
    exact (hint.integrableOn (s := Set.univ)).congr_set_ae lebesgueNNReal_Ioi_zero_ae
  have hlim := tendsto_setIntegral_of_monotone (f := f)
    (s := fun u : ℝ≥0 => Set.Ioc 0 u) (fun _ => measurableSet_Ioc)
    (fun _ _ huv => Set.Ioc_subset_Ioc_right huv) h_int
  have hunion : ∫ r in (⋃ u : ℝ≥0, Set.Ioc 0 u), f r ∂lebesgueNNReal =
      ∫ r, f r ∂lebesgueNNReal := by
    rw [hset, setIntegral_congr_set lebesgueNNReal_Ioi_zero_ae, setIntegral_univ]
  rwa [hunion] at hlim

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For fixed `s, t`, almost surely the product `V s * V t` is Lebesgue integrable on `ℝ≥0`, and its
integrals over `(0, u]` tend to the integral over `ℝ≥0` as `u → ∞`. -/
private lemma ae_integrable_mul_and_tendsto {V : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hV : ∀ t, IsStronglyPredictable 𝓕 (V t))
    (hV2 : ∀ t, ∀ᵐ ω ∂P, ∫⁻ r, ‖V t r ω‖ₑ ^ (2 : ℕ) ∂lebesgueNNReal < ∞) (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, Integrable (fun r => V s r ω * V t r ω) lebesgueNNReal ∧
      Tendsto (fun u : ℝ≥0 => ∫ r in Set.Ioc 0 u, V s r ω * V t r ω ∂lebesgueNNReal) atTop
        (𝓝 (∫ r, V s r ω * V t r ω ∂lebesgueNNReal)) := by
  have hmeas (q : ℝ≥0) (ω : Ω) : Measurable fun r : ℝ≥0 => V q r ω :=
    measurable_section_of_isStronglyProgressive (hV q).isStronglyProgressive ω
  filter_upwards [hV2 s, hV2 t] with ω hsω htω
  have hms : MemLp (fun r => V s r ω) 2 lebesgueNNReal :=
    memLp_two_of_lintegral_enorm_sq_lt_top (hmeas s ω) hsω
  have hmt : MemLp (fun r => V t r ω) 2 lebesgueNNReal :=
    memLp_two_of_lintegral_enorm_sq_lt_top (hmeas t ω) htω
  have hint : Integrable (fun r => V s r ω * V t r ω) lebesgueNNReal := by
    have h := hms.integrable_mul hmt
    have hfun : ((fun r : ℝ≥0 => V s r ω) * fun r => V t r ω) =
        fun r => V s r ω * V t r ω := by
      funext r
      rfl
    rwa [hfun] at h
  exact ⟨hint, tendsto_setIntegral_Ioc_atTop hint⟩

/-- [kallenberg2021], Theorem 19.9 (i): the stochastic integrals of predictable processes with
covariance `min s t` exist and yield a Brownian motion. -/
theorem exists_isBrownianReal_isTerminalIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianReal 𝓕 P X) {V : ℝ≥0 → ℝ≥0 → Ω → ℝ}
    (hV : ∀ t, IsStronglyPredictable 𝓕 (V t))
    (hV2 : ∀ t, ∀ᵐ ω ∂P, ∫⁻ r, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hinner : ∀ s t : ℝ≥0, ∀ᵐ ω ∂P, ∫ r, V s r ω * V t r ω ∂lebesgueNNReal = min s t) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsBrownianReal Y P ∧
      ∀ t, IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ X) (fun _ ↦ V t) (Y t) := by
  have hXcov := isCovariation_brownian hX.isBrownianReal hX.hasIndepFutureIncrements
  have hXclm : IsContinuousLocalMartingale 𝓕 P X := hXcov.1
  have hXC : IsCovariation 𝓕 P X X (fun u _ => (u : ℝ)) := hXcov.2
  have hMI (t : ℝ≥0) : IsMartingaleIntegrand 𝓕 P X (V t) := by
    rw [(isMartingaleIntegrand_iff_and_stepProcess h𝓕 hXclm hXC).1 (V t)]
    refine ⟨(hV t).isStronglyProgressive, ?_⟩
    filter_upwards [hV2 t] with ω hω
    intro u
    have hle : (∫⁻ r in Set.Ioc 0 u, ‖V t r ω‖ₑ ^ (2 : ℕ) ∂lebesgueNNReal) < ∞ := by
      refine lt_of_le_of_lt ?_ hω
      simpa using lintegral_mono_set (Set.subset_univ (Set.Ioc 0 u))
        (f := fun r => ‖V t r ω‖ₑ ^ (2 : ℕ)) (μ := lebesgueNNReal)
    simpa [increasingIntegral, pathMeasure_coe_eq_lebesgueNNReal] using hle
  have hex : ∀ t : ℝ≥0, ∃ I : ℝ≥0 → Ω → ℝ,
      IsStochasticIntegral 𝓕 P X (V t) I ∧ ∀ ω, (Continuous fun u => I u ω) ∧ I 0 ω = 0 :=
    fun t => exists_isStochasticIntegral h𝓕 hXclm (hMI t)
  choose N hN hNc using hex
  have hC (s t : ℝ≥0) : IsCovariation 𝓕 P (N s) (N t)
      (finiteVariationIntegral (fun u ω => V s u ω * V t u ω) (fun u _ => (u : ℝ))) :=
    isCovariation_isStochasticIntegral h𝓕 (hN s) (hN t) hXC
  have hlimC (s t : ℝ≥0) : ∀ᵐ ω ∂P,
      Tendsto (fun u => finiteVariationIntegral (fun r ω => V s r ω * V t r ω)
        (fun u _ => (u : ℝ)) u ω) atTop (𝓝 (min s t)) := by
    filter_upwards [ae_integrable_mul_and_tendsto hV hV2 s t, hinner s t] with ω hint hinnerω
    have h_eq : ∀ u : ℝ≥0,
        finiteVariationIntegral (fun r ω => V s r ω * V t r ω) (fun u _ => (u : ℝ)) u ω =
          ∫ r in Set.Ioc 0 u, V s r ω * V t r ω ∂lebesgueNNReal := by
      intro u
      exact pathIntegral_coe_eq (fun r => V s r ω * V t r ω) u
    have hlim := hint.2
    rw [hinnerω] at hlim
    exact hlim.congr' (Eventually.of_forall fun u => (h_eq u).symm)
  obtain ⟨Y0, hY0m, hY0lim, hY0G⟩ :=
    isConditionallyCenteredGaussian_of_tendsto_covariation (𝓕 := 𝓕) (P := P) h𝓕
      (T := ℝ≥0) (M := N)
      (C := fun s t => finiteVariationIntegral (fun u ω => V s u ω * V t u ω) (fun u _ => (u : ℝ)))
      (ρ := fun s t _ => min (s : ℝ) (t : ℝ))
      (fun t => (hN t).isContinuousLocalMartingale)
      (fun t => ae_of_all P fun ω => (hNc t ω).2)
      (fun s t => hC s t)
      (fun _ _ => measurable_const)
      (fun s t => hlimC s t)
  have hY0GP : IsGaussianProcess Y0 P ∧ (∀ t, ∫ ω, Y0 t ω ∂P = 0) ∧
      ∀ s t, cov[Y0 s, Y0 t; P] = min (s : ℝ) (t : ℝ) :=
    isGaussianProcess_of_isConditionallyCenteredGaussian (T := ℝ≥0) (X := Y0) (𝓕.le 0)
      (ρ := fun s t => min (s : ℝ) (t : ℝ)) (fun s t => min_comm (s : ℝ) (t : ℝ)) hY0G
  have hY0pre : IsPreBrownianReal Y0 P :=
    IsGaussianProcess.isPreBrownianReal_of_covariance hY0GP.1 hY0GP.2.1
      (fun s t hst => by
        rw [hY0GP.2.2 s t, min_eq_left (by exact_mod_cast hst : (s : ℝ) ≤ (t : ℝ))])
  obtain ⟨Y, hYm, hYX, hYholder⟩ := Kallenberg.Internal.Brownian.exists_holder_version hY0pre 0
  have hYcont : ∀ ω, Continuous fun t : ℝ≥0 => Y t ω := by
    intro ω
    refine Kallenberg.Internal.Brownian.continuous_of_forall_holderOnWith (p := 1 / 8) (by norm_num) ?_
    have h := hYholder ω (1 / 8) (by norm_num) (by norm_num)
    exact h
  have hYpre : IsPreBrownianReal Y P := hY0pre.congr fun t => (hYX t).symm
  have hYb : IsBrownianReal Y P := ⟨hYpre, ae_of_all P hYcont⟩
  refine ⟨Y, hYb, fun t => ?_⟩
  refine ⟨fun _ => N t, ?_, ?_⟩
  · intro i
    exact hN t
  · filter_upwards [hY0lim t, hYX t] with ω hlim hYXω
    simpa [hYXω] using hlim

end

end Kallenberg.Internal.BrownianCalculus
