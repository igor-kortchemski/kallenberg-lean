/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.SquareIntegrableIntegrands
public import Kallenberg.Internal.Semimartingales.PredictableIntegralMeasurability
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # The energy of an integrand

The energy `(∫₀^τ V² d[M])^{1/2}` of a predictable integrand `V` for a local martingale `M` up to an
optional time `τ`: monotonicity, measurability and dominated convergence of its mean. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The supremum of `(V² · Q)_t^{1/2}` over the finite times `t ≤ τ`. -/
noncomputable def energy (V Q : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ ω), increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ)

/-- The measure `dQ` on `(0, τ]`, restricted to `(0, ∞)`. -/
noncomputable def stoppedMeasure (Q : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : Measure ℝ≥0 :=
  (pathMeasure fun t ↦ stoppedProcess Q τ t ω).restrict (⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (n : ℝ≥0))

/-- Integrals with respect to `stoppedMeasure` are the suprema over `n` of the increasing integrals
with respect to the stopped process. -/
theorem lintegral_stoppedMeasure (f : ℝ≥0 → Ω → ℝ≥0∞) (Q : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    ∫⁻ s, f s ω ∂stoppedMeasure Q τ ω = ⨆ n : ℕ, increasingIntegral f (stoppedProcess Q τ) (n : ℝ≥0) ω :=
  setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun i j hij ↦ Set.Ioc_subset_Ioc_right (by exact_mod_cast hij))

/-- The energy is monotone in the absolute value of the integrand. -/
theorem energy_mono {V W Q : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : ∀ s, |W s ω| ≤ |V s ω|) :
    energy W Q τ ω ≤ energy V Q τ ω := by
  refine iSup₂_mono fun t _ ↦ ENNReal.rpow_le_rpow (lintegral_mono fun s ↦ ?_) (by norm_num)
  refine pow_le_pow_left' ?_ 2
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h s)

/-- For a nondecreasing right-continuous path `Q`, `0` at time `0`, the supremum is the root of one
integral. -/
theorem energy_eq {V Q : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hmono : Monotone fun t ↦ Q t ω)
    (hrc : IsRightContinuous fun t ↦ Q t ω) (h0 : Q 0 ω = 0) :
    energy V Q τ ω = (∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂stoppedMeasure Q τ ω) ^ (1 / 2 : ℝ) := by
  have hstop (t : ℝ≥0) : increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (stoppedProcess Q τ) t ω =
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q (min (t : WithTop ℝ≥0) (τ ω)).untopA ω := by
    cases h : τ ω with
    | top =>
      have h1 : (fun s ↦ stoppedProcess Q τ s ω) = fun s ↦ Q s ω :=
        funext fun s ↦ stoppedProcess_eq_of_le (by rw [h]; exact le_top)
      simp only [increasingIntegral, h1, untopA_min_top]
    | coe c => rw [increasingIntegral_stoppedProcess hmono hrc h0 h, untopA_min_coe]
  rw [lintegral_stoppedMeasure (fun s ω ↦ ‖V s ω‖ₑ ^ 2)]
  refine le_antisymm (iSup₂_le fun t ht ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)) (rpow_half_le_iff.2 (iSup_le fun n ↦ ?_))
  · obtain ⟨n, hn⟩ := exists_nat_ge t
    refine le_iSup_of_le n ?_
    rw [hstop]
    refine lintegral_mono_set (Set.Ioc_subset_Ioc_right ?_)
    rw [← WithTop.coe_le_coe, coe_untopA_min]
    exact le_min (WithTop.coe_le_coe.2 hn) ht
  · rw [hstop, ← rpow_half_le_iff]
    refine le_iSup₂_of_le (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA ?_ le_rfl
    rw [coe_untopA_min]
    exact min_le_right _ _

/-- For a covariation `Q = [M, M]`, almost surely the energy of every integrand is the root of one
integral. -/
theorem ae_energy_eq [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ V : ℝ≥0 → Ω → ℝ, energy V Q τ ω = (∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂stoppedMeasure Q τ ω) ^ (1 / 2 : ℝ) := by
  have hM := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨-, hc, h0, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hM hM).2.2 Q hQ
  filter_upwards [ae_monotone_of_isOptionalCovariation_self h𝓕 hQ, hc, h0] with ω h1 h2 h3 V
  exact energy_eq h1 h2.isRightContinuous h3

/-- The energy of a predictable process with respect to a covariation `[M, M]` is a.e. measurable.
-/
theorem aemeasurable_energy [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M Q V : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hV : IsPredictableProcess 𝓕 P V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) : AEMeasurable (energy V Q τ) P := by
  have hM := (isSemimartingale_of_isOptionalCovariation hQ).1
  obtain ⟨ha, hc, h0, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hM hM).2.2 Q hQ
  obtain ⟨Q', hQ', hQQ'⟩ := (exists_isRightContinuous_indistinguishable h𝓕 ha (hc.mono fun ω h ↦ h.isRightContinuous)).2
    (h0.and (ae_monotone_of_isOptionalCovariation_self h𝓕 hQ))
  obtain ⟨V', hV', hVV'⟩ := hV
  have hg : Measurable fun x : ℝ ↦ ‖x‖ₑ ^ 2 := measurable_enorm.pow_const 2
  have hf : IsStronglyPredictable 𝓕 fun s ω ↦ ‖V' s ω‖ₑ ^ 2 := (hg.comp hV'.measurable).stronglyMeasurable
  have h1 (n : ℕ) : Measurable fun ω ↦ increasingIntegral (fun s ω ↦ ‖V' s ω‖ₑ ^ 2) (stoppedProcess Q' τ) (n : ℝ≥0) ω :=
    (adapted_increasingIntegral_of_isCadlag
      (fun t ↦ (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hQ'.adapted t).stronglyMeasurable)
        (.of_forall hQ'.isRightContinuous) hτ t).measurable)
      (fun ω ↦ monotone_stoppedProcess (hQ'.mono ω)) (fun ω ↦ isRightContinuous_stoppedProcess (hQ'.isRightContinuous ω) τ)
      hf.isStronglyProgressive _).mono (𝓕.le _) le_rfl
  refine ((Measurable.iSup h1).pow_const (1 / 2 : ℝ)).aemeasurable.congr ?_
  filter_upwards [ae_energy_eq h𝓕 hQ τ, hQQ', hVV'] with ω h2 h3 h4
  rw [h2, ← lintegral_stoppedMeasure (fun s ω ↦ ‖V' s ω‖ₑ ^ 2)]
  simp only [stoppedMeasure, stoppedProcess, h3, h4]

/-- Step for [kallenberg2021], Theorem 20.13: dominated convergence, for `dQ` and then for `P`. -/
theorem tendsto_lintegral_energy [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M Q V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P M M Q) (hV : IsPredictableProcess 𝓕 P V) (hW : ∀ n, IsPredictableProcess 𝓕 P (W n))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hfin : ∫⁻ ω, energy V Q τ ω ∂P < ∞)
    (hle : ∀ n s ω, |W n s ω| ≤ |V s ω|) (hlim : ∀ s ω, ∀ᶠ n in atTop, W n s ω = 0) :
    Tendsto (fun n ↦ ∫⁻ ω, energy (W n) Q τ ω ∂P) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := P)]
  refine tendsto_lintegral_of_dominated_convergence' (energy V Q τ) (fun n ↦ aemeasurable_energy h𝓕 hQ (hW n) hτ)
    (fun n ↦ .of_forall fun ω ↦ energy_mono fun s ↦ hle n s ω) hfin.ne ?_
  filter_upwards [ae_energy_eq h𝓕 hQ τ, ae_lt_top' (aemeasurable_energy h𝓕 hQ hV hτ) hfin.ne,
    ae_all_iff.2 fun n ↦ ae_measurable_path_of_isPredictableProcess (hW n)] with ω h1 h2 h3
  simp only [h1] at h2 ⊢
  have h4 : Tendsto (fun n ↦ ∫⁻ s, ‖W n s ω‖ₑ ^ 2 ∂stoppedMeasure Q τ ω) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := stoppedMeasure Q τ ω)]
    refine tendsto_lintegral_of_dominated_convergence' (fun s ↦ ‖V s ω‖ₑ ^ 2) (fun n ↦ ((h3 n).enorm.pow_const 2).aemeasurable)
      (fun n ↦ .of_forall fun s ↦ pow_le_pow_left' ?_ 2) ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h2).ne
      (.of_forall fun s ↦ ?_)
    · rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hle n s ω)
    · refine tendsto_const_nhds.congr' ((hlim s ω).mono fun n hn ↦ ?_)
      simp [hn]
  have h5 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h4
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h5

end Kallenberg.Internal.Semimartingales
