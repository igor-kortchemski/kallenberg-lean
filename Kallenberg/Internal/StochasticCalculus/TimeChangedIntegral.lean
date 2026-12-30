/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.TimeChangedFiltration
public import Kallenberg.Internal.StochasticCalculus.TimeChangeDecomposition
public import Kallenberg.Internal.StochasticCalculus.ExponentialSmoothing
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence
public import Kallenberg.Internal.StochasticCalculus.TimeChangeCrossing
public import Kallenberg.Internal.StochasticCalculus.TimeChangeStepFlatness
public import Kallenberg.Internal.StochasticCalculus.TimeChangeErrors

/-! # Auxiliary results ([kallenberg2021], 18.24 (ii): time change of the stochastic integral)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Approximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.StochasticCalculus

private lemma two_mul_le_sq_add (x y : ℝ≥0∞) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  rcases eq_or_ne x ⊤ with hx | hx
  · subst hx; simp
  rcases eq_or_ne y ⊤ with hy | hy
  · subst hy; simp
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  have h : (2 : ℝ) * (x : ℝ) * (y : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ))]
  exact_mod_cast h

private lemma add_sq_le_two_mul_sq (x y : ℝ≥0∞) :
    (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
    _ ≤ x ^ 2 + (x ^ 2 + y ^ 2) + y ^ 2 := by
        gcongr
        exact two_mul_le_sq_add x y
    _ = 2 * x ^ 2 + 2 * y ^ 2 := by ring

private lemma enorm_sub_sq_le (a b : ℝ) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  calc ‖a - b‖ₑ ^ 2 ≤ (‖a‖ₑ + ‖b‖ₑ) ^ 2 := by
        gcongr
        calc ‖a - b‖ₑ = ‖a + (-b)‖ₑ := by ring_nf
          _ ≤ ‖a‖ₑ + ‖-b‖ₑ := enorm_add_le _ _
          _ = ‖a‖ₑ + ‖b‖ₑ := by rw [enorm_neg]
    _ ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := add_sq_le_two_mul_sq _ _

/-! ### Main theorem -/

section MainTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {τ : ℝ≥0 → Ω → ℝ≥0}

set_option maxHeartbeats 400000 in
-- the proof combines several measure-theoretic estimates and a subsequence argument
set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 18.24 (ii): if `X` is a `τ`-continuous semi-martingale and `V` is in
`L(X)`, then `V ∘ τ` is in `L̂(X ∘ τ)` for `𝓖`, and `(V ∘ τ) · (X ∘ τ) = (V · X) ∘ τ`. -/
theorem isSemimartingaleIntegral_timeChange (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ)
    {X V Y : ℝ≥0 → Ω → ℝ} (hXτ : IsTimeChangeContinuous P τ X) (hV : IsSemimartingaleIntegrand 𝓕 P X V)
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    IsExtendedSemimartingaleIntegrand hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ V (τ s ω) ω) ∧
      IsSemimartingaleIntegral hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ V (τ s ω) ω)
        fun s ω ↦ Y (τ s ω) ω := by
  classical
  let 𝓖 := hτ.filtration
  haveI h𝓖rc : 𝓖.IsRightContinuous :=
    (isRightContinuous_and_isCompleteFor_timeChange (P := P) (𝓕 := 𝓕) hτ).1 ‹𝓕.IsRightContinuous›
  have h𝓖 : 𝓖.IsCompleteFor P :=
    (isRightContinuous_and_isCompleteFor_timeChange (P := P) (𝓕 := 𝓕) hτ).2 h𝓕
  obtain ⟨M, A, hXdec, hMV, hAV⟩ := hV
  obtain ⟨hMflat, hAflat⟩ := ae_flat_of_isTimeChangeContinuous h𝓕 hτ hXdec hXτ
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  let Mtilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ M (τ s ω) ω
  let Atilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ A (τ s ω) ω
  let Xtilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ X (τ s ω) ω
  let Vtilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ V (τ s ω) ω
  let Ytilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ Y (τ s ω) ω
  have hQcov : IsCovariation 𝓕 P M M Q :=
    (isCovariation_covariation h𝓕 hXdec.isContinuousLocalMartingale hXdec.isContinuousLocalMartingale).1
  have hQflat : IsTimeChangeFlat P τ Q :=
    isTimeChangeFlat_covariation_self h𝓕 hτ hXdec.isContinuousLocalMartingale hMflat
  have hXdecτ : IsContinuousSemimartingaleDecomposition 𝓖 P Xtilde Mtilde Atilde :=
    isContinuousSemimartingaleDecomposition_timeChange h𝓕 hτ hXdec hXτ
  have hXtildeSM : IsContinuousSemimartingale 𝓖 P Xtilde := ⟨Mtilde, Atilde, hXdecτ⟩
  have hMtildelocal : IsContinuousLocalMartingale 𝓖 P Mtilde :=
    isLocalMartingale_comp_timeChange h𝓕 hτ hXdec.isContinuousLocalMartingale hMflat
  have hMdec0 : IsContinuousSemimartingaleDecomposition 𝓕 P M M 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hXdec.isContinuousLocalMartingale
  have hMτc : IsTimeChangeContinuous P τ M := by
    filter_upwards [hXdec.isContinuousLocalMartingale.continuous, hMflat] with ω h1 h2
    exact ⟨h1, h2⟩
  have hC_M : IsSemimartingaleCovariation 𝓕 P M M Q := ⟨M, 0, M, 0, hMdec0, hMdec0, hQcov⟩
  have hCt_M : IsSemimartingaleCovariation 𝓖 P Mtilde Mtilde (fun s ω ↦ Q (τ s ω) ω) :=
    isSemimartingaleCovariation_timeChange h𝓕 hτ hMτc hMτc hC_M
  have hMdec0_𝓖 : IsContinuousSemimartingaleDecomposition 𝓖 P Mtilde Mtilde 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hMtildelocal
  have hQtildedecomp : IsCovariation 𝓖 P Mtilde Mtilde (fun s ω ↦ Q (τ s ω) ω) :=
    (isSemimartingaleCovariation_iff h𝓖 hMdec0_𝓖 hMdec0_𝓖 _).1 hCt_M
  have hQtildechosen : IsCovariation 𝓖 P Mtilde Mtilde (covariation 𝓖 P Mtilde Mtilde) :=
    (isCovariation_covariation h𝓖 hMtildelocal hMtildelocal).1
  have hQtildeind : Indistinguishable P (covariation 𝓖 P Mtilde Mtilde) (fun s ω ↦ Q (τ s ω) ω) :=
    isCovariation_unique h𝓖 hMtildelocal hMtildelocal hQtildechosen hQtildedecomp
  have hpmQtilde : ∀ᵐ ω ∂P, pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω) =
      pathMeasure (fun r ↦ Q (τ r ω) ω) :=
    (pathMeasure_congr_of_indistinguishable hQtildeind).1
  have hAtildecont : ∀ᵐ ω ∂P, Continuous fun r ↦ Atilde r ω :=
    continuous_comp_timeChange_of_flat hτ hXdec.continuous_variation hAflat
  have hAtildevar : HasLocallyFiniteVariation P Atilde :=
    hasLocallyFiniteVariation_comp_timeChange hτ hXdec.hasLocallyFiniteVariation
  -- The elementary approximation.
  have hVmem0 : IsSemimartingaleIntegrand 𝓕 P X V := ⟨M, A, hXdec, hMV, hAV⟩
  obtain ⟨W, hW, hWlim⟩ := exists_isElementary_tsum_lt_top h𝓕 hXdec hQcov hVmem0
  let Wtilde : ℕ → StepProcess 𝓖 := fun n ↦ timeChangeStepProcess hτ (W n) (hW n)
  let F : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ (Wtilde n).toProcess
  have hWprog : ∀ n, IsStronglyProgressive 𝓕 (W n).toProcess := fun n ↦
    (stepProcess_isStronglyPredictable_and_zero (W n)).1.isStronglyProgressive
  have hVprog : IsStronglyProgressive 𝓕 V := hMV.isStronglyProgressive
  have hFprog : ∀ n, IsStronglyProgressive 𝓖 (F n) := fun n ↦
    (stepProcess_isStronglyPredictable_and_zero (Wtilde n)).1.isStronglyProgressive
  let V' : ℝ≥0 → Ω → ℝ := fun s ω ↦ limUnder atTop (fun n ↦ F n s ω)
  have hV'prog : IsStronglyProgressive 𝓖 V' := isStronglyProgressive_limUnder hFprog
  -- Original error functions.
  let Eorig : ℕ → ℝ≥0 → Ω → ℝ≥0∞ := fun n T ω ↦
    increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q T ω +
      ∫⁻ u in Set.Ioc 0 T, ‖(W n).toProcess u ω - V u ω‖ₑ ∂pathVariationMeasure (fun u ↦ A u ω)
  have hWlim' : ∀ᵐ ω ∂P, (∑' n, Eorig n (n : ℝ≥0) ω < ∞) ∧
      ∀ T : ℝ≥0, Tendsto (fun n ↦ Eorig n T ω) atTop (𝓝 0) := by
    simpa only [Eorig] using hWlim
  -- Time-changed error functions (against `Vtilde`).
  let Etilde : ℕ → ℝ≥0 → Ω → ℝ≥0∞ := fun n s ω ↦
    increasingIntegral (fun r ω ↦ ‖F n r ω - Vtilde r ω‖ₑ ^ 2)
        (covariation 𝓖 P Mtilde Mtilde) s ω +
      ∫⁻ r in Set.Ioc 0 s, ‖F n r ω - Vtilde r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω)
  have hE_le : ∀ᵐ ω ∂P, ∀ n s, Etilde n s ω ≤ Eorig n (τ s ω) ω := by
    have hM_eq : ∀ n, ∀ᵐ ω ∂P, ∀ s,
        increasingIntegral (fun r ω ↦ ‖F n r ω - Vtilde r ω‖ₑ ^ 2)
            (covariation 𝓖 P Mtilde Mtilde) s ω =
          increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q (τ s ω) ω :=
      fun n ↦ increasingIntegral_timeChange_eq h𝓕 hτ hXdec.isContinuousLocalMartingale hMflat (hW n) (hWprog n) hVprog
    have hA_le : ∀ n, ∀ᵐ ω ∂P, ∀ s,
        ∫⁻ r in Set.Ioc 0 s, ‖F n r ω - Vtilde r ω‖ₑ
            ∂pathVariationMeasure (fun r ↦ Atilde r ω) ≤
          ∫⁻ u in Set.Ioc 0 (τ s ω), ‖(W n).toProcess u ω - V u ω‖ₑ
            ∂pathVariationMeasure (fun u ↦ A u ω) :=
      fun n ↦ variationIntegral_timeChange_le hτ hXdec.continuous_variation hXdec.hasLocallyFiniteVariation hAflat (hW n) (hWprog n) hVprog
    rw [ae_all_iff]
    intro n
    filter_upwards [hM_eq n, hA_le n] with ω hMω hAω
    intro s
    simp only [Etilde, Eorig]
    exact add_le_add (le_of_eq (hMω s)) (hAω s)
  -- Finiteness of Eorig for each fixed step process.
  have hWmem : ∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n).toProcess := fun n ↦
    (isSemimartingaleIntegral_stepProcess h𝓕 ⟨M, A, hXdec⟩ (W n)).1
  have hWmart : ∀ n, IsMartingaleIntegrand 𝓕 P M (W n).toProcess := fun n ↦
    ((isSemimartingaleIntegrand_iff h𝓕 hXdec hQcov (hWprog n)).1.mp (hWmem n)).1
  have hWvar : ∀ n, IsVariationIntegrand 𝓕 P A (W n).toProcess := fun n ↦
    ((isSemimartingaleIntegrand_iff h𝓕 hXdec hQcov (hWprog n)).1.mp (hWmem n)).2
  have hEorig_top : ∀ n, ∀ᵐ ω ∂P, ∀ T, Eorig n T ω < ∞ := by
    intro n
    filter_upwards [hWmart n |>.lt_top, hMV.lt_top, hWvar n |>.lt_top, hAV.lt_top] with ω hWM hVM hWA hVA
    intro T
    have hWsec : Measurable fun s : ℝ≥0 ↦ (W n).toProcess s ω :=
      measurable_section_of_isStronglyProgressive (hWprog n) ω
    have hMterm : increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q T ω < ∞ := by
      have hle : increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q T ω ≤
          increasingIntegral (fun u ω ↦ 2 * ‖(W n).toProcess u ω‖ₑ ^ 2 + 2 * ‖V u ω‖ₑ ^ 2) Q T ω :=
        lintegral_mono fun u ↦ enorm_sub_sq_le _ _
      have hadd : increasingIntegral (fun u ω ↦ 2 * ‖(W n).toProcess u ω‖ₑ ^ 2 + 2 * ‖V u ω‖ₑ ^ 2) Q T ω =
          2 * increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω‖ₑ ^ 2) Q T ω +
            2 * increasingIntegral (fun u ω ↦ ‖V u ω‖ₑ ^ 2) Q T ω := by
        have hW2 : Measurable fun u : ℝ≥0 ↦ ‖(W n).toProcess u ω‖ₑ ^ 2 :=
          (hWsec.enorm).pow_const 2
        have hV2 : Measurable fun u : ℝ≥0 ↦ ‖V u ω‖ₑ ^ 2 :=
          ((measurable_section_of_isStronglyProgressive hVprog ω).enorm).pow_const 2
        simp only [increasingIntegral]
        rw [lintegral_add_left (hW2.const_mul 2) (fun u ↦ 2 * ‖V u ω‖ₑ ^ 2),
          lintegral_const_mul 2 hW2, lintegral_const_mul 2 hV2]
      rw [hadd] at hle
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) (hWM T), ENNReal.mul_lt_top (by norm_num) (hVM T)⟩)
    have hAterm : ∫⁻ u in Set.Ioc 0 T, ‖(W n).toProcess u ω - V u ω‖ₑ
        ∂pathVariationMeasure (fun u ↦ A u ω) < ∞ := by
      have hle : ∫⁻ u in Set.Ioc 0 T, ‖(W n).toProcess u ω - V u ω‖ₑ
          ∂pathVariationMeasure (fun u ↦ A u ω) ≤
          ∫⁻ u in Set.Ioc 0 T, (‖(W n).toProcess u ω‖ₑ + ‖V u ω‖ₑ)
            ∂pathVariationMeasure (fun u ↦ A u ω) :=
        lintegral_mono fun u ↦ by
          calc ‖(W n).toProcess u ω - V u ω‖ₑ = ‖(W n).toProcess u ω + (-V u ω)‖ₑ := by ring_nf
            _ ≤ ‖(W n).toProcess u ω‖ₑ + ‖-V u ω‖ₑ := enorm_add_le _ _
            _ = ‖(W n).toProcess u ω‖ₑ + ‖V u ω‖ₑ := by rw [enorm_neg]
      have hadd : ∫⁻ u in Set.Ioc 0 T, (‖(W n).toProcess u ω‖ₑ + ‖V u ω‖ₑ)
          ∂pathVariationMeasure (fun u ↦ A u ω) =
          ∫⁻ u in Set.Ioc 0 T, ‖(W n).toProcess u ω‖ₑ ∂pathVariationMeasure (fun u ↦ A u ω) +
            ∫⁻ u in Set.Ioc 0 T, ‖V u ω‖ₑ ∂pathVariationMeasure (fun u ↦ A u ω) :=
        lintegral_add_left (hWsec.enorm) (fun u ↦ ‖V u ω‖ₑ)
      rw [hadd] at hle
      exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hWA T, hVA T⟩)
    exact ENNReal.add_lt_top.mpr ⟨hMterm, hAterm⟩
  have hEorig_all : ∀ᵐ ω ∂P, ∀ n T, Eorig n T ω < ∞ := by
    rw [ae_all_iff]
    exact hEorig_top
  -- Summability of the time-changed errors.
  have hEtilde_sum : ∀ᵐ ω ∂P, ∀ s, ∑' n, Etilde n s ω < ∞ := by
    filter_upwards [hWlim', hE_le, hEorig_all] with ω hlimω hleω htopω
    intro s
    obtain ⟨N, hN⟩ := exists_nat_ge (τ s ω)
    apply tsum_lt_top_of_eventually_le (N := N) (e := fun n ↦ Etilde n s ω)
      (f := fun n ↦ Eorig n (n : ℝ≥0) ω)
    · intro n hn
      refine (hleω n s).trans ?_
      have hτn : τ s ω ≤ (n : ℝ≥0) := hN.trans (by exact_mod_cast hn)
      simp only [Eorig]
      have h1 : increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q (τ s ω) ω ≤
          increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q (n : ℝ≥0) ω :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_right hτn)
      have h2 : ∫⁻ u in Set.Ioc 0 (τ s ω), ‖(W n).toProcess u ω - V u ω‖ₑ
            ∂pathVariationMeasure (fun u ↦ A u ω) ≤
          ∫⁻ u in Set.Ioc 0 (n : ℝ≥0), ‖(W n).toProcess u ω - V u ω‖ₑ
            ∂pathVariationMeasure (fun u ↦ A u ω) :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_right hτn)
      exact add_le_add h1 h2
    · intro n _
      exact (hleω n s).trans_lt (htopω n (τ s ω))
    · exact hlimω.1
  -- Almost sure convergence of the errors to zero for all times.
  have hEtilde_lim : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun n ↦ Etilde n s ω) atTop (𝓝 0) := by
    filter_upwards [hWlim', hE_le, hEtilde_sum] with ω hlimω hleω hsumω
    intro s
    have hdiag : Tendsto (fun n ↦ Eorig n (n : ℝ≥0) ω) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (by
        have h := hlimω.1
        exact h.ne)
    obtain ⟨N, hN⟩ := exists_nat_ge (τ s ω)
    have hle_n : ∀ n ≥ N, Etilde n s ω ≤ Eorig n (n : ℝ≥0) ω := by
      intro n hn
      refine (hleω n s).trans ?_
      have hτn : τ s ω ≤ (n : ℝ≥0) := hN.trans (by exact_mod_cast hn)
      simp only [Eorig]
      have h1 : increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q (τ s ω) ω ≤
          increasingIntegral (fun u ω ↦ ‖(W n).toProcess u ω - V u ω‖ₑ ^ 2) Q (n : ℝ≥0) ω :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_right hτn)
      have h2 : ∫⁻ u in Set.Ioc 0 (τ s ω), ‖(W n).toProcess u ω - V u ω‖ₑ
            ∂pathVariationMeasure (fun u ↦ A u ω) ≤
          ∫⁻ u in Set.Ioc 0 (n : ℝ≥0), ‖(W n).toProcess u ω - V u ω‖ₑ
            ∂pathVariationMeasure (fun u ↦ A u ω) :=
        lintegral_mono_set (Set.Ioc_subset_Ioc_right hτn)
      exact add_le_add h1 h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiag ?_ ?_
    · exact Eventually.of_forall fun n ↦ zero_le
    · filter_upwards [eventually_ge_atTop N] with n hn using hle_n n hn
  have hVtilde_meas : Measurable (Function.uncurry Vtilde) := by
    have hVmeas : Measurable (Function.uncurry V) := IsStronglyProgressive.measurable_uncurry hVprog
    have hτmeas : Measurable (Function.uncurry τ) := measurable_uncurry_timeChange hτ
    have hpair : Measurable fun p : ℝ≥0 × Ω ↦ ((Function.uncurry τ) p, p.2) :=
      hτmeas.prodMk measurable_snd
    have heq : (Function.uncurry Vtilde) =
        (Function.uncurry V) ∘ fun p : ℝ≥0 × Ω ↦ ((Function.uncurry τ) p, p.2) := by
      funext p
      rfl
    rw [heq]
    exact hVmeas.comp hpair
  -- Convergence of `F n` to `Vtilde` almost everywhere for the integrator measure, and hence `V' = Vtilde` a.e.
  have hμ0 : ∀ᵐ ω ∂P, integratorMeasure 𝓖 P Mtilde Atilde ω {0} = 0 := by
    filter_upwards [hQtildechosen.continuous, hAtildecont, hAtildevar] with ω hQcontω hAcontω hAvarω
    simp only [integratorMeasure]
    have h1 : pathMeasure (fun s ↦ covariation 𝓖 P Mtilde Mtilde s ω) {0} = 0 :=
      pathMeasure_singleton_zero_of_continuous hQcontω 0
    have h2 : pathVariationMeasure (fun s ↦ Atilde s ω) {0} = 0 :=
      pathVariationMeasure_singleton_zero hAvarω hAcontω.isRightContinuous
    simp [h1, h2]
  have hconv_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂integratorMeasure 𝓖 P Mtilde Atilde ω,
      Tendsto (fun n ↦ F n r ω) atTop (𝓝 (Vtilde r ω)) := by
    filter_upwards [hEtilde_sum, hEtilde_lim, hQtildechosen.continuous, hAtildecont, hAtildevar, hμ0]
      with ω hsumω hlimω hQcontω hAcontω hAvarω hμ0ω
    have hconv_m : ∀ m : ℕ, ∀ᵐ r ∂(integratorMeasure 𝓖 P Mtilde Atilde ω).restrict (Set.Ioc 0 (m : ℝ≥0)),
        Tendsto (fun n ↦ F n r ω) atTop (𝓝 (Vtilde r ω)) := by
      intro m
      let μM : Measure ℝ≥0 := (pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω)).restrict (Set.Ioc 0 (m : ℝ≥0))
      let μA : Measure ℝ≥0 := (pathVariationMeasure (fun r ↦ Atilde r ω)).restrict (Set.Ioc 0 (m : ℝ≥0))
      have hμ_split : (integratorMeasure 𝓖 P Mtilde Atilde ω).restrict (Set.Ioc 0 (m : ℝ≥0)) = μM + μA := by
        simp only [integratorMeasure, μM, μA, Measure.restrict_add]
      have hVtilde_sec : Measurable fun r : ℝ≥0 ↦ Vtilde r ω :=
        hVtilde_meas.comp (measurable_id.prodMk measurable_const)
      have hMmeas : ∀ n, Measurable fun r : ℝ≥0 ↦ ‖F n r ω - Vtilde r ω‖ₑ ^ 2 := fun n ↦
        (((measurable_section_of_isStronglyProgressive (hFprog n) ω).sub hVtilde_sec).enorm).pow_const 2
      have hAmeas : ∀ n, Measurable fun r : ℝ≥0 ↦ ‖F n r ω - Vtilde r ω‖ₑ := fun n ↦
        ((measurable_section_of_isStronglyProgressive (hFprog n) ω).sub hVtilde_sec).enorm
      have hM_conv : ∀ᵐ r ∂μM, Tendsto (fun n ↦ F n r ω) atTop (𝓝 (Vtilde r ω)) := by
        have hsumM : ∫⁻ r, (∑' n, ‖F n r ω - Vtilde r ω‖ₑ ^ 2) ∂μM < ∞ := by
          have heq : ∫⁻ r, (∑' n, ‖F n r ω - Vtilde r ω‖ₑ ^ 2) ∂μM =
              ∑' n, ∫⁻ r, ‖F n r ω - Vtilde r ω‖ₑ ^ 2 ∂μM :=
            lintegral_tsum (fun n ↦ (hMmeas n).aemeasurable)
          rw [heq]
          have hle : ∀ n, ∫⁻ r, ‖F n r ω - Vtilde r ω‖ₑ ^ 2 ∂μM ≤ Etilde n (m : ℝ≥0) ω := by
            intro n
            simp only [Etilde, μM, increasingIntegral]
            exact le_add_of_nonneg_right zero_le
          exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) (hsumω (m : ℝ≥0))
        filter_upwards [ae_lt_top (Measurable.tsum hMmeas) hsumM.ne] with r hr
        have hsq : Tendsto (fun n ↦ ‖F n r ω - Vtilde r ω‖ₑ ^ 2) atTop (𝓝 0) :=
          ENNReal.tendsto_atTop_zero_of_tsum_ne_top hr.ne
        exact (tendsto_iff_enorm_sub_tendsto_zero (f := fun n ↦ F n r ω) (b := Vtilde r ω)).mpr
          (tendsto_enorm_of_tendsto_enorm_pow_two hsq)
      have hA_conv : ∀ᵐ r ∂μA, Tendsto (fun n ↦ F n r ω) atTop (𝓝 (Vtilde r ω)) := by
        have hsumA : ∫⁻ r, (∑' n, ‖F n r ω - Vtilde r ω‖ₑ) ∂μA < ∞ := by
          have heq : ∫⁻ r, (∑' n, ‖F n r ω - Vtilde r ω‖ₑ) ∂μA =
              ∑' n, ∫⁻ r, ‖F n r ω - Vtilde r ω‖ₑ ∂μA :=
            lintegral_tsum (fun n ↦ (hAmeas n).aemeasurable)
          rw [heq]
          have hle : ∀ n, ∫⁻ r, ‖F n r ω - Vtilde r ω‖ₑ ∂μA ≤ Etilde n (m : ℝ≥0) ω := by
            intro n
            simp only [Etilde, μA, increasingIntegral]
            exact le_add_of_nonneg_left zero_le
          exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) (hsumω (m : ℝ≥0))
        filter_upwards [ae_lt_top (Measurable.tsum hAmeas) hsumA.ne] with r hr
        have hen : Tendsto (fun n ↦ ‖F n r ω - Vtilde r ω‖ₑ) atTop (𝓝 0) :=
          ENNReal.tendsto_atTop_zero_of_tsum_ne_top hr.ne
        exact (tendsto_iff_enorm_sub_tendsto_zero (f := fun n ↦ F n r ω) (b := Vtilde r ω)).mpr hen
      rw [hμ_split, ae_add_measure_iff]
      exact ⟨hM_conv, hA_conv⟩
    let μ := integratorMeasure 𝓖 P Mtilde Atilde ω
    let bad : Set ℝ≥0 := {r | ¬ Tendsto (fun n ↦ F n r ω) atTop (𝓝 (Vtilde r ω))}
    have hbad_m : ∀ m : ℕ, μ (bad ∩ Set.Ioc 0 (m : ℝ≥0)) = 0 := by
      intro m
      have h := hconv_m m
      rw [ae_iff] at h
      rw [Measure.restrict_apply' measurableSet_Ioc] at h
      exact h
    have hbad_univ : μ bad = 0 := by
      have hsub : bad ⊆ ({0} : Set ℝ≥0) ∪ ⋃ m : ℕ, (bad ∩ Set.Ioc 0 (m : ℝ≥0)) := by
        intro r hr
        by_cases hr0 : r = 0
        · exact Or.inl hr0
        · right
          have hpos : 0 < r := pos_iff_ne_zero.mpr hr0
          obtain ⟨m, hm⟩ := exists_nat_ge r
          exact Set.mem_iUnion.mpr ⟨m, hr, hpos, hm⟩
      refine measure_mono_null hsub ?_
      rw [measure_union_null_iff]
      exact ⟨hμ0ω, measure_iUnion_null hbad_m⟩
    rw [ae_iff]
    exact hbad_univ
  -- `V'` and `Vtilde` agree almost everywhere for the integrator measure.
  have hV'_eq : ∀ᵐ ω ∂P, ∀ᵐ r ∂integratorMeasure 𝓖 P Mtilde Atilde ω, V' r ω = Vtilde r ω := by
    filter_upwards [hconv_ae] with ω hω
    filter_upwards [hω] with r hr
    exact hr.limUnder_eq
  -- `V'` belongs to `L(X̃)`.
  have hV'_M_top : ∀ᵐ ω ∂P, ∀ s, increasingIntegral (fun r ω ↦ ‖V' r ω‖ₑ ^ 2)
      (covariation 𝓖 P Mtilde Mtilde) s ω < ∞ := by
    have hVtildeM : ∀ᵐ ω ∂P, ∀ s, increasingIntegral (fun r ω ↦ ‖Vtilde r ω‖ₑ ^ 2)
        (covariation 𝓖 P Mtilde Mtilde) s ω < ∞ := by
      filter_upwards [hMV.lt_top, increasingIntegral_comp_timeChange_covariation_eq h𝓕 hτ hXdec.isContinuousLocalMartingale hMflat hVprog]
        with ω hlt hEq
      intro s
      rw [hEq s]
      exact hlt (τ s ω)
    filter_upwards [hV'_eq, hVtildeM] with ω hEqω htopω
    intro s
    have hμM : pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω) ≤
        integratorMeasure 𝓖 P Mtilde Atilde ω := by
      simp only [integratorMeasure]
      exact Measure.le_add_right le_rfl
    have hae : ∀ᵐ r ∂(pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω)).restrict (Set.Ioc 0 s),
        V' r ω = Vtilde r ω :=
      ae_restrict_of_ae (ae_mono hμM hEqω)
    have hcongr : increasingIntegral (fun r ω ↦ ‖V' r ω‖ₑ ^ 2)
        (covariation 𝓖 P Mtilde Mtilde) s ω =
        increasingIntegral (fun r ω ↦ ‖Vtilde r ω‖ₑ ^ 2)
        (covariation 𝓖 P Mtilde Mtilde) s ω := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with r hr
      rw [hr]
    rw [hcongr]
    exact htopω s
  have hV'_A_top : ∀ᵐ ω ∂P, ∀ s, ∫⁻ r in Set.Ioc 0 s, ‖V' r ω‖ₑ
      ∂pathVariationMeasure (fun r ↦ Atilde r ω) < ∞ := by
    have hVtildeA : ∀ᵐ ω ∂P, ∀ s, ∫⁻ r in Set.Ioc 0 s, ‖Vtilde r ω‖ₑ
        ∂pathVariationMeasure (fun r ↦ Atilde r ω) < ∞ := by
      filter_upwards [hAV.lt_top, lintegral_enorm_comp_timeChange_pathVariationMeasure_le hτ hXdec.continuous_variation hXdec.hasLocallyFiniteVariation hAflat hVprog]
        with ω hlt hle
      intro s
      exact lt_of_le_of_lt (hle s) (hlt (τ s ω))
    filter_upwards [hV'_eq, hVtildeA] with ω hEqω htopω
    intro s
    have hμA : pathVariationMeasure (fun r ↦ Atilde r ω) ≤
        integratorMeasure 𝓖 P Mtilde Atilde ω := by
      simp only [integratorMeasure]
      exact Measure.le_add_left le_rfl
    have hae : ∀ᵐ r ∂(pathVariationMeasure (fun r ↦ Atilde r ω)).restrict (Set.Ioc 0 s),
        V' r ω = Vtilde r ω :=
      ae_restrict_of_ae (ae_mono hμA hEqω)
    have hcongr : ∫⁻ r in Set.Ioc 0 s, ‖V' r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω) =
        ∫⁻ r in Set.Ioc 0 s, ‖Vtilde r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with r hr
      rw [hr]
    rw [hcongr]
    exact htopω s
  have hV'M : IsMartingaleIntegrand 𝓖 P Mtilde V' := ⟨hV'prog, hV'_M_top⟩
  have hV'A : IsVariationIntegrand 𝓖 P Atilde V' := ⟨hV'prog, hV'_A_top⟩
  have hV'mem : IsSemimartingaleIntegrand 𝓖 P Xtilde V' :=
    ⟨Mtilde, Atilde, hXdecτ, hV'M, hV'A⟩
  -- The extended integrand `V ≠ V'` everywhere or a.e.
  have hVeq_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓖 P Mtilde Atilde ω, Vtilde s ω = V' s ω := by
    filter_upwards [hV'_eq] with ω hω
    filter_upwards [hω] with r hr
    exact hr.symm
  have hExt : IsExtendedSemimartingaleIntegrand 𝓖 P Xtilde Vtilde :=
    ⟨hVtilde_meas, Mtilde, Atilde, V', hXdecτ, hV'M, hV'A, hVeq_ae⟩
  -- Construct the stochastic integral of `V'` and the version `Y'`.
  obtain ⟨I', hI', -⟩ := exists_isStochasticIntegral h𝓖 hMtildelocal hV'M
  let Y' : ℝ≥0 → Ω → ℝ := fun s ω ↦ I' s ω + finiteVariationIntegral V' Atilde s ω
  have hY'mem : IsSemimartingaleIntegral 𝓖 P Xtilde V' Y' :=
    (isSemimartingaleIntegral_iff h𝓖 hXdecτ hI' hV'A).1
  -- Now prove `Indistinguishable P Y' Ytilde`.
  have hXflat : IsTimeChangeFlat P τ X := isTimeChangeFlat_of_isTimeChangeContinuous hXτ
  have hQad : Adapted 𝓕 Q :=
    (stronglyAdapted_of_isCovariation hXdec.isContinuousLocalMartingale.stronglyAdapted
      hXdec.isContinuousLocalMartingale.stronglyAdapted hQcov).adapted
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    (isCovariation_self_monotone h𝓕 hXdec.isContinuousLocalMartingale).1 Q hQcov
  have hAvar_ad : Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A s ω) t :=
    adapted_pathVariation_of_ae_continuous_of_isCompleteFor h𝓕 hXdec.adapted_variation hXdec.continuous_variation
  have hAvar_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ pathVariation (fun s ↦ A s ω) t := by
    filter_upwards [hXdec.hasLocallyFiniteVariation] with ω hω
    exact monotone_pathVariation hω
  have hAvar_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ pathVariation (fun s ↦ A s ω) t := by
    filter_upwards [hXdec.hasLocallyFiniteVariation, hXdec.continuous_variation] with ω h1 h2
    exact continuous_pathVariation h1 h2
  have hM_meas : ∀ t : ℝ≥0, ∀ n, AEMeasurable (fun ω ↦ increasingIntegral
      (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t ω) P := by
    intro t n
    have hDprog : IsStronglyProgressive 𝓕 (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) :=
      fun i ↦ (((hWprog n).sub hVprog i).enorm.pow_const 2).stronglyMeasurable
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQad hQmono hQcov.continuous hDprog).1 t
    exact (h.mono (𝓕.le t) le_rfl).aemeasurable
  have hA_meas : ∀ t : ℝ≥0, ∀ n, AEMeasurable (fun ω ↦ ∫⁻ s in Set.Ioc 0 t,
      ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)) P := by
    intro t n
    have hDprog : IsStronglyProgressive 𝓕 (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ) :=
      fun i ↦ ((hWprog n).sub hVprog i).enorm.stronglyMeasurable
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hAvar_ad hAvar_mono hAvar_cont hDprog).1 t
    have h' : Measurable[𝓕 t] (fun ω ↦ ∫⁻ s in Set.Ioc 0 t,
        ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)) := by
      simpa only [increasingIntegral, pathVariationMeasure] using h
    exact (h'.mono (𝓕.le t) le_rfl).aemeasurable
  have hconv_orig : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (W n).integral X s ω - Y s ω) t) atTop (fun _ ↦ 0) := by
    intro t
    have hconvM : ∀ᵐ ω ∂P, Tendsto (fun n ↦ increasingIntegral
        (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t ω) atTop (𝓝 0) := by
      filter_upwards [hWlim'] with ω hω
      have h := hω.2 t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun n ↦ zero_le) ?_
      exact Eventually.of_forall fun n ↦ le_add_of_nonneg_right zero_le
    have hconvA : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫⁻ s in Set.Ioc 0 t,
        ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)) atTop (𝓝 0) := by
      filter_upwards [hWlim'] with ω hω
      have h := hω.2 t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun n ↦ zero_le) ?_
      exact Eventually.of_forall fun n ↦ le_add_of_nonneg_left zero_le
    exact tendstoInMeasure_runningSup_integral_of_error h𝓕 hXdec hVmem0
      (fun n ↦ (isSemimartingaleIntegral_stepProcess h𝓕 ⟨M, A, hXdec⟩ (W n)).1) hY
      (fun n ↦ (isSemimartingaleIntegral_stepProcess h𝓕 ⟨M, A, hXdec⟩ (W n)).2) t
      (tendstoInMeasure_zero_of_ae (hM_meas t) hconvM)
      (tendstoInMeasure_zero_of_ae (hA_meas t) hconvA)
  obtain ⟨φ, hφmono, hφae⟩ := exists_subseq_ae_tendsto_runningSup hconv_orig
  have hQtilde_ad : Adapted 𝓖 (covariation 𝓖 P Mtilde Mtilde) :=
    (stronglyAdapted_of_isCovariation hMtildelocal.stronglyAdapted hMtildelocal.stronglyAdapted hQtildechosen).adapted
  have hQtilde_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓖 P Mtilde Mtilde t ω :=
    (isCovariation_self_monotone h𝓖 hMtildelocal).1 _ hQtildechosen
  have hAtvar_ad : Adapted 𝓖 fun t ω ↦ pathVariation (fun s ↦ Atilde s ω) t :=
    adapted_pathVariation_of_ae_continuous_of_isCompleteFor h𝓖 hXdecτ.adapted_variation hAtildecont
  have hAtvar_mono : ∀ᵐ ω ∂P, Monotone fun t ↦ pathVariation (fun s ↦ Atilde s ω) t := by
    filter_upwards [hAtildevar] with ω hω
    exact monotone_pathVariation hω
  have hAtvar_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ pathVariation (fun s ↦ Atilde s ω) t := by
    filter_upwards [hAtildevar, hAtildecont] with ω h1 h2
    exact continuous_pathVariation h1 h2
  have hV'err_meas : ∀ t : ℝ≥0, ∀ n, AEMeasurable (fun ω ↦ increasingIntegral
      (fun r ω ↦ ‖F n r ω - V' r ω‖ₑ ^ 2) (covariation 𝓖 P Mtilde Mtilde) t ω) P := by
    intro t n
    have hDprog : IsStronglyProgressive 𝓖 (fun r ω ↦ ‖F n r ω - V' r ω‖ₑ ^ 2) :=
      fun i ↦ (((hFprog n).sub hV'prog i).enorm.pow_const 2).stronglyMeasurable
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓖 hQtilde_ad hQtilde_mono hQtildechosen.continuous hDprog).1 t
    exact (h.mono (𝓖.le t) le_rfl).aemeasurable
  have hV'errA_meas : ∀ t : ℝ≥0, ∀ n, AEMeasurable (fun ω ↦ ∫⁻ r in Set.Ioc 0 t,
      ‖F n r ω - V' r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω)) P := by
    intro t n
    have hDprog : IsStronglyProgressive 𝓖 (fun r ω ↦ ‖F n r ω - V' r ω‖ₑ) :=
      fun i ↦ ((hFprog n).sub hV'prog i).enorm.stronglyMeasurable
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓖 hAtvar_ad hAtvar_mono hAtvar_cont hDprog).1 t
    have h' : Measurable[𝓖 t] (fun ω ↦ ∫⁻ r in Set.Ioc 0 t,
        ‖F n r ω - V' r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω)) := by
      simpa only [increasingIntegral, pathVariationMeasure] using h
    exact (h'.mono (𝓖.le t) le_rfl).aemeasurable
  have hconv_tilde : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ↦ runningSup (fun s ω ↦ (Wtilde n).integral Xtilde s ω - Y' s ω) t) atTop (fun _ ↦ 0) := by
    intro t
    have hV'eq_ae_t : ∀ᵐ ω ∂P, ∀ n,
        increasingIntegral (fun r ω ↦ ‖F n r ω - V' r ω‖ₑ ^ 2) (covariation 𝓖 P Mtilde Mtilde) t ω =
        increasingIntegral (fun r ω ↦ ‖F n r ω - Vtilde r ω‖ₑ ^ 2) (covariation 𝓖 P Mtilde Mtilde) t ω ∧
        ∫⁻ r in Set.Ioc 0 t, ‖F n r ω - V' r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω) =
        ∫⁻ r in Set.Ioc 0 t, ‖F n r ω - Vtilde r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω) := by
      filter_upwards [hV'_eq] with ω hω
      intro n
      have hμM : pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω) ≤
          integratorMeasure 𝓖 P Mtilde Atilde ω := by
        simp only [integratorMeasure]; exact Measure.le_add_right le_rfl
      have hμA : pathVariationMeasure (fun r ↦ Atilde r ω) ≤
          integratorMeasure 𝓖 P Mtilde Atilde ω := by
        simp only [integratorMeasure]; exact Measure.le_add_left le_rfl
      constructor
      · refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_mono hμM hω)] with r hr
        rw [hr]
      · refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_mono hμA hω)] with r hr
        rw [hr]
    have hconvM' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ increasingIntegral
        (fun r ω ↦ ‖F n r ω - V' r ω‖ₑ ^ 2) (covariation 𝓖 P Mtilde Mtilde) t ω) atTop (𝓝 0) := by
      filter_upwards [hEtilde_lim, hV'eq_ae_t] with ω hlimω hEqω
      have h := hlimω t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun n ↦ zero_le) ?_
      exact Eventually.of_forall fun n ↦ by rw [(hEqω n).1]; exact le_add_of_nonneg_right zero_le
    have hconvA' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫⁻ r in Set.Ioc 0 t,
        ‖F n r ω - V' r ω‖ₑ ∂pathVariationMeasure (fun r ↦ Atilde r ω)) atTop (𝓝 0) := by
      filter_upwards [hEtilde_lim, hV'eq_ae_t] with ω hlimω hEqω
      have h := hlimω t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun n ↦ zero_le) ?_
      exact Eventually.of_forall fun n ↦ by rw [(hEqω n).2]; exact le_add_of_nonneg_left zero_le
    exact tendstoInMeasure_runningSup_integral_of_error h𝓖 hXdecτ hV'mem
      (fun n ↦ (isSemimartingaleIntegral_stepProcess h𝓖 hXtildeSM (Wtilde n)).1) hY'mem
      (fun n ↦ (isSemimartingaleIntegral_stepProcess h𝓖 hXtildeSM (Wtilde n)).2) t
      (tendstoInMeasure_zero_of_ae (hV'err_meas t) hconvM')
      (tendstoInMeasure_zero_of_ae (hV'errA_meas t) hconvA')
  have hY' : ∀ k : ℕ, TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦
      (Wtilde (φ n)).integral Xtilde s ω - Y' s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) :=
    fun k ↦ (hconv_tilde k).comp hφmono.tendsto_atTop
  have hWint_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ s : ℝ≥0,
      (W (φ n)).integral X (τ s ω) ω = (Wtilde (φ n)).integral Xtilde s ω := by
    rw [ae_all_iff]
    intro n
    exact stepProcess_integral_comp_timeChange_ae hτ hXflat (W (φ n)) (hW (φ n))
  have hconv_Ytilde_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto (fun n ↦ runningSup (fun s ω ↦
      (Wtilde (φ n)).integral Xtilde s ω - Ytilde s ω) (k : ℝ≥0) ω) atTop (𝓝 0) := by
    filter_upwards [hφae, hWint_ae] with ω hsubω hintω
    intro k
    have hbound : ∀ n, runningSup (fun s ω ↦ (Wtilde (φ n)).integral Xtilde s ω - Ytilde s ω)
        (k : ℝ≥0) ω ≤ runningSup (fun t ω ↦ (W (φ n)).integral X t ω - Y t ω) (τ k ω) ω := by
      intro n
      refine iSup₂_le fun s hs ↦ ?_
      have hτs : (τ s ω : ℝ≥0) ≤ τ k ω := hτ.mono ω hs
      have h1 : (Wtilde (φ n)).integral Xtilde s ω - Ytilde s ω =
          (W (φ n)).integral X (τ s ω) ω - Y (τ s ω) ω := by
        rw [hintω n s]
      change ‖(Wtilde (φ n)).integral Xtilde s ω - Ytilde s ω‖ₑ ≤
        runningSup (fun t ω ↦ (W (φ n)).integral X t ω - Y t ω) (τ k ω) ω
      rw [h1]
      exact le_iSup₂_of_le (f := fun (t : ℝ≥0) (_ : t ≤ τ k ω) ↦
        ‖(W (φ n)).integral X t ω - Y t ω‖ₑ) (τ s ω) hτs le_rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hsubω (τ k ω))
      (Eventually.of_forall fun n ↦ zero_le) (Eventually.of_forall hbound)
  have hYtSM : IsContinuousSemimartingale 𝓕 P Y := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hY).2
  obtain ⟨MY, AY, hYdec⟩ := hYtSM
  have hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω := by
    filter_upwards [hYdec.isContinuousLocalMartingale.continuous, hYdec.continuous_variation,
      hYdec.indistinguishable] with ω h1 h2 h3
    have hYeq : (fun t ↦ Y t ω) = fun t ↦ MY t ω + AY t ω := funext h3
    rw [hYeq]
    exact h1.add h2
  have hYtad : Adapted 𝓖 Ytilde :=
    (stronglyAdapted_comp_timeChange_of_ae_continuous h𝓕 hτ hYdec.adapted.stronglyAdapted hYcont).adapted
  have hYtrc : ∀ᵐ ω ∂P, IsRightContinuous fun s ↦ Ytilde s ω := by
    filter_upwards [hYcont] with ω hω
    exact (hτ.isRightContinuous ω).continuous_comp hω
  have hYtilde : ∀ k : ℕ, TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦
      (Wtilde (φ n)).integral Xtilde s ω - Ytilde s ω) (k : ℝ≥0)) atTop (fun _ ↦ 0) := by
    intro k
    refine tendstoInMeasure_zero_of_ae (Z := fun n ω ↦ runningSup (fun s ω ↦
      (Wtilde (φ n)).integral Xtilde s ω - Ytilde s ω) (k : ℝ≥0) ω) ?_ ?_
    · intro n
      have hZmem := (isSemimartingaleIntegral_stepProcess h𝓖 hXtildeSM (Wtilde (φ n))).2
      have hZSM : IsContinuousSemimartingale 𝓖 P ((Wtilde (φ n)).integral Xtilde) :=
        (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓖 hZmem).2
      obtain ⟨MZ, AZ, hZdec⟩ := hZSM
      have hZad : Adapted 𝓖 ((Wtilde (φ n)).integral Xtilde) := hZdec.adapted
      have hZcont : ∀ᵐ ω ∂P, Continuous fun s ↦ (Wtilde (φ n)).integral Xtilde s ω := by
        filter_upwards [hZdec.isContinuousLocalMartingale.continuous, hZdec.continuous_variation,
          hZdec.indistinguishable] with ω h1 h2 h3
        have hZeq : (fun s ↦ (Wtilde (φ n)).integral Xtilde s ω) =
            fun s ↦ MZ s ω + AZ s ω := funext h3
        rw [hZeq]
        exact h1.add h2
      have hMae : ∀ t, AEMeasurable (fun ω ↦ (Wtilde (φ n)).integral Xtilde t ω - Ytilde t ω) P := by
        intro t
        have h1 : AEMeasurable (fun ω ↦ (Wtilde (φ n)).integral Xtilde t ω) P :=
          ((hZad t).mono (𝓖.le t) le_rfl).aemeasurable
        have h2 : AEMeasurable (fun ω ↦ Ytilde t ω) P :=
          ((hYtad t).mono (𝓖.le t) le_rfl).aemeasurable
        exact h1.sub h2
      have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun s ↦
          (Wtilde (φ n)).integral Xtilde s ω - Ytilde s ω := by
        filter_upwards [hZcont, hYtrc] with ω h1 h2
        exact h1.isRightContinuous.sub h2
      exact aemeasurable_runningSup _ hMae hMrc (k : ℝ≥0)
    · filter_upwards [hconv_Ytilde_ae] with ω hω
      exact hω k
  have hind : Indistinguishable P Ytilde Y' := indistinguishable_of_runningSup_tendsto hYtilde hY'
  exact ⟨hExt, ⟨Mtilde, Atilde, V', I', hXdecτ, hI', hV'A, hVeq_ae, by simpa only [Y'] using hind⟩⟩

end MainTheorem

end Kallenberg.Internal.StochasticCalculus

