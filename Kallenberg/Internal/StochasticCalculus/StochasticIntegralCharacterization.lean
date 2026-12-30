/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.IntegralQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.ExponentialSmoothing
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability

/-! # Auxiliary results ([kallenberg2021], 18.22: characterization of the stochastic integral)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Approximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Elementary helpers for the zero integrator and zero variation -/

private lemma isVariationIntegrand_zero_integrator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) :
    IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V := by
  refine ⟨hV, ?_⟩
  filter_upwards with ω t
  rw [pathVariationMeasure_const 0]
  simp

private lemma isContinuousSemimartingaleDecomposition_self {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) := by
  refine ⟨hM.stronglyAdapted.adapted, hM, (stronglyAdapted_zero ℝ 𝓕).adapted, ?_, ?_, ?_, ?_⟩
  · exact ae_of_all _ fun _ => continuous_const
  · exact ae_of_all _ fun _ => rfl
  · exact ae_of_all _ fun _ => locallyBoundedVariationOn_zero
  · filter_upwards with ω t
    simp

/-- Continuity of `x ↦ ‖x‖ₑ ^ 2` on `ℝ`. -/
private lemma continuous_enorm_sq : Continuous fun x : ℝ ↦ ‖x‖ₑ ^ 2 := by
  have hfun : (fun x : ℝ ↦ ‖x‖ₑ ^ 2) = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2) := by
    funext x
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
  rw [hfun]
  exact ENNReal.continuous_ofReal.comp (continuous_pow 2)

/-- The squared extended norm of the difference of two strongly progressive processes is strongly
progressive. -/
private lemma isStronglyProgressive_enorm_sq_sub {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyProgressive 𝓕 U) (hV : IsStronglyProgressive 𝓕 V) :
    IsStronglyProgressive 𝓕 (fun s ω ↦ ‖U s ω - V s ω‖ₑ ^ 2) := by
  intro t
  exact continuous_enorm_sq.comp_stronglyMeasurable ((hU.sub hV) t)

/-- Convergence in measure of the running supremum at time `0` follows from convergence at time `1`.
-/
private lemma tendstoInMeasure_runningSup_zero_of_one {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (h : TendstoInMeasure P (fun n ↦ runningSup (W n) (1 : ℝ≥0)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ↦ runningSup (W n) (0 : ℝ≥0)) atTop (fun _ ↦ 0) := by
  intro ε hε
  have hmono : ∀ n ω, runningSup (W n) 0 ω ≤ runningSup (W n) 1 ω := by
    intro n ω
    refine iSup₂_le fun s hs => ?_
    have hs0 : s = 0 := le_antisymm hs zero_le
    subst hs0
    exact le_iSup₂_of_le (0 : ℝ≥0) (by norm_num : (0 : ℝ≥0) ≤ 1) le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ ↦ zero_le) ?_
  intro n
  refine measure_mono (fun ω hω => ?_)
  have h1 : ε ≤ runningSup (W n) 0 ω := by simpa using hω
  have h2 : ε ≤ runningSup (W n) 1 ω := h1.trans (hmono n ω)
  simpa using h2

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Characterization of continuous linear extensions of the elementary integral: assuming every
`V ∈ L(M)` has `Φ V` a version of `V · M`, `Φ` is a continuous linear extension. -/
private lemma isContinuousLinearIntegral_of_forall_isStochasticIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hΦ : ∀ V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M V → IsStochasticIntegral 𝓕 P M V (Φ V)) :
    IsContinuousLinearIntegral 𝓕 P M Φ := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _
    have hstep := isStochasticIntegral_stepProcess h𝓕 hM V
    have hΦstep := hΦ V.toProcess hstep.integrand
    exact isStochasticIntegral_unique h𝓕 hΦstep hstep
  · intro U V hU hV a b
    have hIU := hΦ U hU
    have hIV := hΦ V hV
    have hlin := isStochasticIntegral_linear_integrand h𝓕 hIU hIV a b
    have hΦlin := hΦ (fun t ω ↦ a * U t ω + b * V t ω) hlin.integrand
    exact isStochasticIntegral_unique h𝓕 hΦlin hlin
  · intro V hV t ht hconv
    have hI : ∀ n, IsStochasticIntegral 𝓕 P M (V n) (Φ (V n)) := fun n => hΦ (V n) (hV n)
    have hQ : ∀ _n : ℕ, IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
      fun _ => (isCovariation_covariation h𝓕 hM hM).1
    exact (tendstoInMeasure_runningSup_integral_martingale_iff h𝓕
      (M := fun _ => M) (V := V) (I := fun n ↦ Φ (V n))
      (Q := fun _ => covariation 𝓕 P M M) hI hQ t).2 hconv

/-- If `Φ` is a continuous linear extension of the elementary integral, then `Φ V` is a version of
`V · M` for every `V` in `L(M)`. -/
private lemma forall_isStochasticIntegral_of_isContinuousLinearIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ}
    (hΦ : IsContinuousLinearIntegral 𝓕 P M Φ) :
    ∀ V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M V → IsStochasticIntegral 𝓕 P M V (Φ V) := by
  intro V hV
  obtain ⟨I₀, hI₀, -⟩ := exists_isStochasticIntegral h𝓕 hM hV
  have hQcov : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  have hQ : IsCovariation 𝓕 P M M Q := hQcov
  have hXself : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hM
  have hV' : IsSemimartingaleIntegrand 𝓕 P M V :=
    ⟨M, fun _ _ ↦ (0 : ℝ), hXself, hV, isVariationIntegrand_zero_integrator hV.isStronglyProgressive⟩
  obtain ⟨W, hW, hlim⟩ := exists_isElementary_tendsto h𝓕 hXself hQ hV'
  -- Convergence of the squared error against `Q` in measure.
  have hWint : ∀ n : ℕ, IsMartingaleIntegrand 𝓕 P M (W n).toProcess :=
    fun n => (isMartingaleIntegrand_iff_and_stepProcess h𝓕 hM hQ).2 (W n)
  have hconv_all : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t) atTop
        (fun _ ↦ 0) := by
    intro t
    have hae : ∀ᵐ ω ∂P, Tendsto
        (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t ω)
        atTop (𝓝 0) := by
      filter_upwards [hlim] with ω hω
      have hsum := (hω t).1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) ?_
      intro n
      exact le_add_of_nonneg_right zero_le
    have hmeas : ∀ n : ℕ, AEMeasurable
        (increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t) P := by
      intro n
      have hQad : Adapted 𝓕 Q :=
        (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ).adapted
      have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := ae_monotone_covariation h𝓕 hM
      have hQcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Q t ω := hQ.continuous
      have hprog : IsStronglyProgressive 𝓕
          (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) :=
        isStronglyProgressive_enorm_sq_sub (hWint n).isStronglyProgressive hV.isStronglyProgressive
      have had := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQad hQmono hQcont hprog).1
      exact ((had t).mono (𝓕.le t) le_rfl).aemeasurable
    exact tendstoInMeasure_zero_of_ae
      (Z := fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t)
      hmeas hae
  -- Rewrite the error process in the form required by linearity.
  let D : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ 1 * (W n).toProcess t ω + (-1) * V t ω
  have hD_eq : ∀ n : ℕ, (fun s ω ↦ ‖D n s ω‖ₑ ^ 2) =
      fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2 := by
    intro n
    funext s ω
    have hD : D n s ω = (W n).toProcess s ω - V s ω := by
      simp [D]
      ring
    rw [hD]
  have hconv_D : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ increasingIntegral (fun s ω ↦ ‖D n s ω‖ₑ ^ 2) Q t) atTop (fun _ ↦ 0) := by
    intro t
    refine TendstoInMeasure.congr
      (f := fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t)
      (fun n => EventuallyEq.of_eq ?_) EventuallyEq.rfl (hconv_all t)
    rw [← hD_eq n]
  have hDint : ∀ n : ℕ, IsMartingaleIntegrand 𝓕 P M (D n) := by
    intro n
    exact (isStochasticIntegral_linear_integrand h𝓕
      (isStochasticIntegral_stepProcess h𝓕 hM (W n)) hI₀ 1 (-1)).integrand
  have hΦD_pos : ∀ t : ℝ≥0, 0 < t →
      TendstoInMeasure P (fun n ↦ runningSup (Φ (D n)) t) atTop (fun _ ↦ 0) := by
    intro t ht
    exact hΦ.continuous D hDint t ht (hconv_D t)
  -- Transfer from `Φ (D n)` to the difference `(W n).integral M - Φ V`.
  have hstep : ∀ n : ℕ, Indistinguishable P (Φ (D n))
      (fun t ω ↦ (W n).integral M t ω - Φ V t ω) := by
    intro n
    have hlin := hΦ.linear ((W n).toProcess) V (hWint n) hV 1 (-1)
    have helem := hΦ.elementary (W n) (hW n)
    refine hlin.trans ?_
    filter_upwards [helem] with ω hω t
    rw [hω t]
    ring
  have hΦV_pos : ∀ t : ℝ≥0, 0 < t →
      TendstoInMeasure P
        (fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - Φ V s ω) t) atTop (fun _ ↦ 0) := by
    intro t ht
    refine TendstoInMeasure.congr_left (fun n => ?_) (hΦD_pos t ht)
    filter_upwards [hstep n] with ω hω
    simp only [runningSup, hω]
  have hΦV_nat : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - Φ V s ω) (k : ℝ≥0)) atTop
        (fun _ ↦ 0) := by
    intro k
    rcases k with _ | k
    · simpa using tendstoInMeasure_runningSup_zero_of_one
        (W := fun n s ω ↦ (W n).integral M s ω - Φ V s ω)
        (hΦV_pos 1 (by norm_num))
    · exact hΦV_pos ((k + 1 : ℕ) : ℝ≥0) (by positivity)
  -- The genuine integral satisfies the same approximation property.
  have hI_step : ∀ n : ℕ, IsStochasticIntegral 𝓕 P M (W n).toProcess ((W n).integral M) :=
    fun n => isStochasticIntegral_stepProcess h𝓕 hM (W n)
  have hI_D : ∀ n : ℕ, IsStochasticIntegral 𝓕 P M (D n)
      (fun t ω ↦ 1 * (W n).integral M t ω + (-1) * I₀ t ω) :=
    fun n => isStochasticIntegral_linear_integrand h𝓕 (hI_step n) hI₀ 1 (-1)
  have hI_combo : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ 1 * (W n).integral M s ω + (-1) * I₀ s ω) t) atTop
        (fun _ ↦ 0) := by
    intro t
    have hiff := tendstoInMeasure_runningSup_integral_martingale_iff h𝓕
      (M := fun _ => M) (V := D)
      (I := fun n t ω ↦ 1 * (W n).integral M t ω + (-1) * I₀ t ω)
      (Q := fun _ => Q) hI_D (fun _ => hQ) t
    exact hiff.2 (hconv_D t)
  have hI_diff_all : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - I₀ s ω) t) atTop (fun _ ↦ 0) := by
    intro t
    have hfun : (fun n : ℕ ↦
        runningSup (fun s ω ↦ 1 * (W n).integral M s ω + (-1) * I₀ s ω) t) =
        fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - I₀ s ω) t := by
      funext n
      congr 1
      funext s ω
      ring
    have h := hI_combo t
    rwa [hfun] at h
  have hI_diff_nat : ∀ k : ℕ, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral M s ω - I₀ s ω) (k : ℝ≥0)) atTop
        (fun _ ↦ 0) :=
    fun k => hI_diff_all (k : ℝ≥0)
  have hind : Indistinguishable P (Φ V) I₀ :=
    indistinguishable_of_runningSup_tendsto
      (Z := fun n ↦ (W n).integral M) (Y := Φ V) (Y' := I₀) hΦV_nat hI_diff_nat
  exact isStochasticIntegral_congr h𝓕 hI₀ (Indistinguishable.refl P M) hind.symm

/-- [kallenberg2021], Theorem 18.22: the integral `V ↦ V · M` is the almost surely unique linear
extension to `L(M)` of the elementary integral on `𝓔` such that, for any `t > 0`,
`(V n² · [M])_t → 0` in probability implies `(V n · M)*_t → 0` in probability. That is, a map `Φ`
has these properties iff `Φ V` is a version of `V · M` for every `V` in `L(M)`; and there is such a
map. -/
theorem isContinuousLinearIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousLinearIntegral 𝓕 P M Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousLinearIntegral 𝓕 P M Φ ↔
        ∀ V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M V → IsStochasticIntegral 𝓕 P M V (Φ V) := by
  have hex : ∃ Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousLinearIntegral 𝓕 P M Φ := by
    classical
    let Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ := fun V ↦
      if hV : IsMartingaleIntegrand 𝓕 P M V then
        Classical.choose (exists_isStochasticIntegral h𝓕 hM hV)
      else 0
    have hΦ : ∀ V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M V →
        IsStochasticIntegral 𝓕 P M V (Φ V) := by
      intro V hV
      dsimp only [Φ]
      rw [dite_eq_left hV]
      exact (Classical.choose_spec (exists_isStochasticIntegral h𝓕 hM hV)).1
    exact ⟨Φ, isContinuousLinearIntegral_of_forall_isStochasticIntegral h𝓕 hM hΦ⟩
  refine ⟨hex, ?_⟩
  intro Φ
  constructor
  · exact forall_isStochasticIntegral_of_isContinuousLinearIntegral h𝓕 hM
  · exact isContinuousLinearIntegral_of_forall_isStochasticIntegral h𝓕 hM

end Main

end Kallenberg.Internal.StochasticCalculus
