/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.TimeChangeStepFlatness

/-! # Change of variables for approximation errors

Estimates comparing integrals and variations before and after a finite time change.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Change of variables for approximation errors -/

section TimeChangeErrors

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {τ : ℝ≥0 → Ω → ℝ≥0}

omit [𝓕.IsRightContinuous] in
/-- A continuous local martingale is a continuous semi-martingale with decomposition `M = M + 0`. -/
lemma isContinuousSemimartingaleDecomposition_add_zero
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousSemimartingaleDecomposition 𝓕 P M M 0 :=
  { adapted := hM.stronglyAdapted.adapted
    isContinuousLocalMartingale := hM
    adapted_variation := (stronglyAdapted_zero ℝ 𝓕).adapted
    continuous_variation := ae_of_all _ fun _ ↦ continuous_const
    zero_variation := ae_of_all _ fun _ ↦ rfl
    hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
    indistinguishable := by filter_upwards with ω t; simp }

/-- The `ℝ≥0∞`-norm of a real sequence tends to `0` if the square of its norm does. -/
lemma tendsto_enorm_of_tendsto_enorm_pow_two {α : Type*} {l : Filter α} {f : α → ℝ}
    (h : Tendsto (fun a ↦ ‖f a‖ₑ ^ 2) l (𝓝 0)) :
    Tendsto (fun a ↦ ‖f a‖ₑ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro ε hε
  have hε2 : 0 < ε ^ 2 := ENNReal.pow_pos hε 2
  filter_upwards [h (ε ^ 2) hε2] with a ha
  by_contra hnot
  have hle : ε < ‖f a‖ₑ := lt_of_not_ge hnot
  have hsq : ε ^ 2 < ‖f a‖ₑ ^ 2 := ENNReal.pow_lt_pow_left (by norm_num) hle
  exact (not_lt_of_ge ha) hsq

set_option linter.style.haveILetI false in
/-- The martingale error integral of a time-changed elementary process equals the original error
integral evaluated at the time change. -/
lemma increasingIntegral_timeChange_eq [IsProbabilityMeasure P]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMflat : IsTimeChangeFlat P τ M) {W : StepProcess 𝓕} (hW : W.IsElementary)
    {V : ℝ≥0 → Ω → ℝ} (hWprog : IsStronglyProgressive 𝓕 W.toProcess)
    (hVprog : IsStronglyProgressive 𝓕 V) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      increasingIntegral (fun r ω ↦ ‖(timeChangeStepProcess hτ W hW).toProcess r ω -
          (fun s ω ↦ V (τ s ω) ω) r ω‖ₑ ^ 2)
          (covariation hτ.filtration P (fun s ω ↦ M (τ s ω) ω) (fun s ω ↦ M (τ s ω) ω)) s ω =
        increasingIntegral (fun u ω ↦ ‖W.toProcess u ω - V u ω‖ₑ ^ 2)
          (covariation 𝓕 P M M) (τ s ω) ω := by
  let 𝓖 := hτ.filtration
  haveI h𝓖rc : 𝓖.IsRightContinuous :=
    (isRightContinuous_and_isCompleteFor_timeChange (P := P) (𝓕 := 𝓕) hτ).1 ‹𝓕.IsRightContinuous›
  have h𝓖 : 𝓖.IsCompleteFor P :=
    (isRightContinuous_and_isCompleteFor_timeChange (P := P) (𝓕 := 𝓕) hτ).2 h𝓕
  let Mtilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ M (τ s ω) ω
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  let Qtilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ Q (τ s ω) ω
  have hQcov : IsCovariation 𝓕 P M M Q := (isCovariation_covariation h𝓕 hM hM).1
  have hQflat : IsTimeChangeFlat P τ Q :=
    isTimeChangeFlat_covariation_self h𝓕 hτ hM hMflat
  have hMdec0 : IsContinuousSemimartingaleDecomposition 𝓕 P M M 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hM
  have hMτc : IsTimeChangeContinuous P τ M := by
    filter_upwards [hM.continuous, hMflat] with ω h1 h2
    exact ⟨h1, h2⟩
  have hC_M : IsSemimartingaleCovariation 𝓕 P M M Q := ⟨M, 0, M, 0, hMdec0, hMdec0, hQcov⟩
  have hC_Mτ : IsSemimartingaleCovariation 𝓖 P Mtilde Mtilde Qtilde :=
    isSemimartingaleCovariation_timeChange h𝓕 hτ hMτc hMτc hC_M
  have hMtildelocal : IsContinuousLocalMartingale 𝓖 P Mtilde :=
    isLocalMartingale_comp_timeChange h𝓕 hτ hM hMflat
  have hMdec0_𝓖 : IsContinuousSemimartingaleDecomposition 𝓖 P Mtilde Mtilde 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hMtildelocal
  have hQtildecov : IsCovariation 𝓖 P Mtilde Mtilde Qtilde :=
    (isSemimartingaleCovariation_iff h𝓖 hMdec0_𝓖 hMdec0_𝓖 Qtilde).1 hC_Mτ
  have hQtildechosen : IsCovariation 𝓖 P Mtilde Mtilde (covariation 𝓖 P Mtilde Mtilde) :=
    (isCovariation_covariation h𝓖 hMtildelocal hMtildelocal).1
  have hQtildeind : Indistinguishable P (covariation 𝓖 P Mtilde Mtilde) Qtilde :=
    isCovariation_unique h𝓖 hMtildelocal hMtildelocal hQtildechosen hQtildecov
  have hpmQtilde : ∀ᵐ ω ∂P, pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω) =
      pathMeasure (fun r ↦ Q (τ r ω) ω) :=
    (pathMeasure_congr_of_indistinguishable hQtildeind).1
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    (isCovariation_self_monotone h𝓕 hM).1 Q hQcov
  have hQtildecont : ∀ᵐ ω ∂P, Continuous fun r ↦ Q (τ r ω) ω :=
    continuous_comp_timeChange_of_flat hτ hQcov.continuous hQflat
  filter_upwards [hpmQtilde, hQcov.continuous, hQmono, hQtildecont, hQflat]
    with ω hpmω hQcontω hQmonoω hQtildecontω hQflatω
  intro s
  let f : ℝ≥0 → ℝ≥0∞ := fun u ↦ ‖W.toProcess u ω - V u ω‖ₑ ^ 2
  have hf : Measurable f := by
    have hWsec : Measurable fun u : ℝ≥0 ↦ W.toProcess u ω :=
      measurable_section_of_isStronglyProgressive hWprog ω
    have hVsec : Measurable fun u : ℝ≥0 ↦ V u ω :=
      measurable_section_of_isStronglyProgressive hVprog ω
    exact ((hWsec.sub hVsec).enorm).pow_const 2
  have hcongr : ∫⁻ r in Set.Ioc 0 s,
      ‖(timeChangeStepProcess hτ W hW).toProcess r ω - V (τ r ω) ω‖ₑ ^ 2
        ∂pathMeasure (fun r ↦ Q (τ r ω) ω) =
      ∫⁻ r in Set.Ioc 0 s, f (τ r ω) ∂pathMeasure (fun r ↦ Q (τ r ω) ω) := by
    classical
    let F : Finset ℝ≥0 := crossingFinset τ W hW ω
    let μ : Measure ℝ≥0 := (pathMeasure (fun r ↦ Q (τ r ω) ω)).restrict (Set.Ioc 0 s)
    have hμ0 : ∀ t : ℝ≥0, μ {t} = 0 := by
      intro t
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      exact measure_mono_null Set.inter_subset_left
        (pathMeasure_singleton_zero_of_continuous hQtildecontω t)
    have hfg : ∀ t, t ∉ F →
        ‖(timeChangeStepProcess hτ W hW).toProcess t ω - V (τ t ω) ω‖ₑ ^ 2 = f (τ t ω) := by
      intro t ht
      dsimp only [f]
      rw [stepProcess_toProcess_comp_timeChange_of_not_mem hτ W hW ω ht]
    change ∫⁻ r, ‖(timeChangeStepProcess hτ W hW).toProcess r ω - V (τ r ω) ω‖ₑ ^ 2 ∂μ =
      ∫⁻ r, f (τ r ω) ∂μ
    exact lintegral_congr_of_eq_off_finset hμ0 F hfg
  have hcomp := lintegral_comp_timeChange (τ := fun r ↦ τ r ω) (x := fun u ↦ Q u ω) (f := f)
    (hτ.mono ω) (hτ.isRightContinuous ω) hQcontω hQmonoω
    (fun s' u hleft hu ↦ hQflatω s' u hleft hu) hf s
  change (∫⁻ r in Set.Ioc 0 s,
      ‖(timeChangeStepProcess hτ W hW).toProcess r ω - V (τ r ω) ω‖ₑ ^ 2
        ∂pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω)) =
    ∫⁻ u in Set.Ioc 0 (τ s ω), f u ∂pathMeasure (fun u ↦ Q u ω)
  rw [hpmω]
  exact hcongr.trans hcomp

/-- The variation error integral of a time-changed elementary process is bounded by the original
variation error integral evaluated at the time change. -/
lemma variationIntegral_timeChange_le [IsProbabilityMeasure P]
    (hτ : IsFiniteTimeChange 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A) (hAflat : IsTimeChangeFlat P τ A)
    {W : StepProcess 𝓕} (hW : W.IsElementary) {V : ℝ≥0 → Ω → ℝ}
    (hWprog : IsStronglyProgressive 𝓕 W.toProcess) (hVprog : IsStronglyProgressive 𝓕 V) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      ∫⁻ r in Set.Ioc 0 s, ‖(timeChangeStepProcess hτ W hW).toProcess r ω -
          (fun s ω ↦ V (τ s ω) ω) r ω‖ₑ
        ∂pathVariationMeasure (fun r ↦ (fun s ω ↦ A (τ s ω) ω) r ω) ≤
      ∫⁻ u in Set.Ioc 0 (τ s ω), ‖W.toProcess u ω - V u ω‖ₑ
        ∂pathVariationMeasure (fun u ↦ A u ω) := by
  filter_upwards [hAcont, hAvar, hAflat] with ω hAcontω hAvarω hAflatω
  intro s
  let R : ℝ≥0 → ℝ := fun u ↦ pathVariation (fun r ↦ A r ω) u
  have hRmono : Monotone R := monotone_pathVariation hAvarω
  have hRcont : Continuous R := continuous_pathVariation hAvarω hAcontω
  let f : ℝ≥0 → ℝ≥0∞ := fun u ↦ ‖W.toProcess u ω - V u ω‖ₑ
  have hf : Measurable f := by
    have hWsec : Measurable fun u : ℝ≥0 ↦ W.toProcess u ω :=
      measurable_section_of_isStronglyProgressive hWprog ω
    have hVsec : Measurable fun u : ℝ≥0 ↦ V u ω :=
      measurable_section_of_isStronglyProgressive hVprog ω
    exact (hWsec.sub hVsec).enorm
  have hcongr : ∫⁻ r in Set.Ioc 0 s,
        ‖(timeChangeStepProcess hτ W hW).toProcess r ω - V (τ r ω) ω‖ₑ
          ∂pathVariationMeasure (fun r ↦ A (τ r ω) ω) =
      ∫⁻ r in Set.Ioc 0 s, f (τ r ω) ∂pathVariationMeasure (fun r ↦ A (τ r ω) ω) := by
    classical
    let F : Finset ℝ≥0 := crossingFinset τ W hW ω
    let μ : Measure ℝ≥0 := (pathVariationMeasure (fun r ↦ A (τ r ω) ω)).restrict (Set.Ioc 0 s)
    have hAtildecont : Continuous fun r ↦ A (τ r ω) ω :=
      continuous_comp_of_flat (hτ.mono ω) (hτ.isRightContinuous ω) hAcontω hAflatω
    have hAtildevar : LocallyBoundedVariationOn (fun r ↦ A (τ r ω) ω) Set.univ := by
      intro a b _ _
      have hmaps_ab : Set.MapsTo (fun r ↦ τ r ω) (Set.Icc a b) (Set.Icc 0 (τ b ω)) :=
        fun r hr ↦ ⟨zero_le, (hτ.mono ω) hr.2⟩
      have hmonoOn : MonotoneOn (fun r ↦ τ r ω) (Set.Icc a b) :=
        (hτ.mono ω).monotoneOn (Set.Icc a b)
      have hcomp := eVariationOn.comp_le_of_monotoneOn (fun r ↦ A r ω) (fun r ↦ τ r ω)
        hmonoOn hmaps_ab
      have hbdd : eVariationOn (fun r ↦ A r ω) (Set.Icc 0 (τ b ω)) ≠ ∞ := by
        have h := hAvarω 0 (τ b ω) (Set.mem_univ _) (Set.mem_univ _)
        simpa only [BoundedVariationOn, Set.univ_inter] using h
      have hcomp' : eVariationOn (fun r ↦ A (τ r ω) ω) (Set.Icc a b) ≤
          eVariationOn (fun r ↦ A r ω) (Set.Icc 0 (τ b ω)) := by
        simpa only [Function.comp_def] using hcomp
      rw [BoundedVariationOn, Set.univ_inter]
      exact ne_top_of_le_ne_top hbdd hcomp'
    have hμ0 : ∀ t : ℝ≥0, μ {t} = 0 := by
      intro t
      rw [Measure.restrict_apply (measurableSet_singleton t)]
      refine measure_mono_null Set.inter_subset_left ?_
      exact pathMeasure_singleton_zero_of_continuous
        (continuous_pathVariation hAtildevar hAtildecont) t
    have hfg : ∀ t, t ∉ F →
        ‖(timeChangeStepProcess hτ W hW).toProcess t ω - V (τ t ω) ω‖ₑ = f (τ t ω) := by
      intro t ht
      dsimp only [f]
      rw [stepProcess_toProcess_comp_timeChange_of_not_mem hτ W hW ω ht]
    change ∫⁻ r, ‖(timeChangeStepProcess hτ W hW).toProcess r ω - V (τ r ω) ω‖ₑ ∂μ =
      ∫⁻ r, f (τ r ω) ∂μ
    exact lintegral_congr_of_eq_off_finset hμ0 F hfg
  have hmeasure_le : pathVariationMeasure (fun r ↦ A (τ r ω) ω) ≤
      pathMeasure (fun s ↦ R (τ s ω)) := by
    change pathMeasure (pathVariation fun r ↦ A (τ r ω) ω) ≤ pathMeasure (fun s ↦ R (τ s ω))
    exact pathMeasure_pathVariation_le_comp_timeChange (τ := fun r ↦ τ r ω) (A := fun r ↦ A r ω)
      (hτ.mono ω) (hτ.isRightContinuous ω) hAcontω hAvarω hAflatω
  have hmono : ∫⁻ r in Set.Ioc 0 s, f (τ r ω) ∂pathVariationMeasure (fun r ↦ A (τ r ω) ω) ≤
      ∫⁻ r in Set.Ioc 0 s, f (τ r ω) ∂pathMeasure (fun s ↦ R (τ s ω)) :=
    lintegral_mono' (Measure.restrict_mono (le_refl (Set.Ioc 0 s)) hmeasure_le) le_rfl
  have hRflat : ∀ s' u, (∀ r < s', τ r ω ≤ u) → u ≤ τ s' ω → R u = R (τ s' ω) := by
    intro s' u hleft hu
    refine pathVariation_eq_of_const_on_Icc hu fun v hv ↦ ?_
    exact hAflatω s' v (fun r hr ↦ (hleft r hr).trans hv.1) hv.2
  have hcomp := lintegral_comp_timeChange (τ := fun r ↦ τ r ω) (x := R) (f := f)
    (hτ.mono ω) (hτ.isRightContinuous ω) hRcont hRmono hRflat hf s
  change (∫⁻ r in Set.Ioc 0 s, ‖(timeChangeStepProcess hτ W hW).toProcess r ω - V (τ r ω) ω‖ₑ
      ∂pathVariationMeasure (fun r ↦ A (τ r ω) ω)) ≤
    ∫⁻ u in Set.Ioc 0 (τ s ω), f u ∂pathMeasure R
  exact hcongr.trans_le (hmono.trans_eq hcomp)

set_option linter.style.haveILetI false in
/-- The pointwise `limUnder` of a sequence of strongly progressive processes is strongly
progressive. -/
lemma isStronglyProgressive_limUnder {𝓖 : Filtration ℝ≥0 m} {F : ℕ → ℝ≥0 → Ω → ℝ}
    (hF : ∀ n, IsStronglyProgressive 𝓖 (F n)) :
    IsStronglyProgressive 𝓖 fun s ω ↦ limUnder atTop (fun n ↦ F n s ω) := by
  intro t
  letI : MeasurableSpace (Set.Iic t × Ω) :=
    (inferInstance : MeasurableSpace (Set.Iic t)).prod (𝓖 t)
  have hFmeas : ∀ n, StronglyMeasurable (fun p : Set.Iic t × Ω ↦ F n p.1 p.2) :=
    fun n ↦ hF n t
  exact StronglyMeasurable.limUnder (l := atTop) (E := ℝ) hFmeas

set_option linter.style.haveILetI false in
/-- The martingale error integral of the time-changed process `V ∘ τ` equals the original error
integral of `V` at the time change. -/
lemma increasingIntegral_comp_timeChange_covariation_eq [IsProbabilityMeasure P]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMflat : IsTimeChangeFlat P τ M) {V : ℝ≥0 → Ω → ℝ}
    (hVprog : IsStronglyProgressive 𝓕 V) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      increasingIntegral (fun r ω ↦ ‖V (τ r ω) ω‖ₑ ^ 2)
        (covariation hτ.filtration P (fun s ω ↦ M (τ s ω) ω) (fun s ω ↦ M (τ s ω) ω)) s ω =
      increasingIntegral (fun u ω ↦ ‖V u ω‖ₑ ^ 2) (covariation 𝓕 P M M) (τ s ω) ω := by
  let 𝓖 := hτ.filtration
  let Mtilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ M (τ s ω) ω
  let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
  let Qtilde : ℝ≥0 → Ω → ℝ := fun s ω ↦ Q (τ s ω) ω
  haveI h𝓖rc : 𝓖.IsRightContinuous :=
    (isRightContinuous_and_isCompleteFor_timeChange (P := P) (𝓕 := 𝓕) hτ).1 ‹𝓕.IsRightContinuous›
  have h𝓖 : 𝓖.IsCompleteFor P :=
    (isRightContinuous_and_isCompleteFor_timeChange (P := P) (𝓕 := 𝓕) hτ).2 h𝓕
  have hQcov : IsCovariation 𝓕 P M M Q := (isCovariation_covariation h𝓕 hM hM).1
  have hQflat : IsTimeChangeFlat P τ Q := isTimeChangeFlat_covariation_self h𝓕 hτ hM hMflat
  have hMdec0 : IsContinuousSemimartingaleDecomposition 𝓕 P M M 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hM
  have hMτc : IsTimeChangeContinuous P τ M := by
    filter_upwards [hM.continuous, hMflat] with ω h1 h2
    exact ⟨h1, h2⟩
  have hC_M : IsSemimartingaleCovariation 𝓕 P M M Q := ⟨M, 0, M, 0, hMdec0, hMdec0, hQcov⟩
  have hCt_M : IsSemimartingaleCovariation 𝓖 P Mtilde Mtilde Qtilde :=
    isSemimartingaleCovariation_timeChange h𝓕 hτ hMτc hMτc hC_M
  have hMtildelocal : IsContinuousLocalMartingale 𝓖 P Mtilde :=
    isLocalMartingale_comp_timeChange h𝓕 hτ hM hMflat
  have hMdec0_𝓖 : IsContinuousSemimartingaleDecomposition 𝓖 P Mtilde Mtilde 0 :=
    isContinuousSemimartingaleDecomposition_add_zero hMtildelocal
  have hQtildedecomp : IsCovariation 𝓖 P Mtilde Mtilde Qtilde :=
    (isSemimartingaleCovariation_iff h𝓖 hMdec0_𝓖 hMdec0_𝓖 Qtilde).1 hCt_M
  have hQtildechosen : IsCovariation 𝓖 P Mtilde Mtilde (covariation 𝓖 P Mtilde Mtilde) :=
    (isCovariation_covariation h𝓖 hMtildelocal hMtildelocal).1
  have hQtildeind : Indistinguishable P (covariation 𝓖 P Mtilde Mtilde) Qtilde :=
    isCovariation_unique h𝓖 hMtildelocal hMtildelocal hQtildechosen hQtildedecomp
  have hpmQtilde : ∀ᵐ ω ∂P, pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω) =
      pathMeasure (fun r ↦ Q (τ r ω) ω) :=
    (pathMeasure_congr_of_indistinguishable hQtildeind).1
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    (isCovariation_self_monotone h𝓕 hM).1 Q hQcov
  have hQtildecont : ∀ᵐ ω ∂P, Continuous fun r ↦ Q (τ r ω) ω :=
    continuous_comp_timeChange_of_flat hτ hQcov.continuous hQflat
  filter_upwards [hpmQtilde, hQcov.continuous, hQmono, hQtildecont, hQflat]
    with ω hpmω hQcontω hQmonoω hQtildecontω hQflatω
  intro s
  let f : ℝ≥0 → ℝ≥0∞ := fun u ↦ ‖V u ω‖ₑ ^ 2
  have hf : Measurable f :=
    ((measurable_section_of_isStronglyProgressive hVprog ω).enorm).pow_const 2
  have hcomp := lintegral_comp_timeChange (τ := fun r ↦ τ r ω) (x := fun u ↦ Q u ω) (f := f)
    (hτ.mono ω) (hτ.isRightContinuous ω) hQcontω hQmonoω
    (fun s' u hleft hu ↦ hQflatω s' u hleft hu) hf s
  change (∫⁻ r in Set.Ioc 0 s, ‖V (τ r ω) ω‖ₑ ^ 2
      ∂pathMeasure (fun r ↦ covariation 𝓖 P Mtilde Mtilde r ω)) =
    ∫⁻ u in Set.Ioc 0 (τ s ω), f u ∂pathMeasure (fun u ↦ Q u ω)
  rw [hpmω]
  exact hcomp

omit [𝓕.IsRightContinuous] in
/-- The variation error integral of `V ∘ τ` is bounded by the original variation error integral
of `V` at the time change. -/
lemma lintegral_enorm_comp_timeChange_pathVariationMeasure_le [IsProbabilityMeasure P]
    (hτ : IsFiniteTimeChange 𝓕 τ)
    {A : ℝ≥0 → Ω → ℝ} (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A) (hAflat : IsTimeChangeFlat P τ A)
    {V : ℝ≥0 → Ω → ℝ} (hVprog : IsStronglyProgressive 𝓕 V) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      ∫⁻ r in Set.Ioc 0 s, ‖V (τ r ω) ω‖ₑ
        ∂pathVariationMeasure (fun r ↦ A (τ r ω) ω) ≤
      ∫⁻ u in Set.Ioc 0 (τ s ω), ‖V u ω‖ₑ
        ∂pathVariationMeasure (fun u ↦ A u ω) := by
  filter_upwards [hAcont, hAvar, hAflat] with ω hAcontω hAvarω hAflatω
  intro s
  let R : ℝ≥0 → ℝ := fun u ↦ pathVariation (fun r ↦ A r ω) u
  have hRmono : Monotone R := monotone_pathVariation hAvarω
  have hRcont : Continuous R := continuous_pathVariation hAvarω hAcontω
  let f : ℝ≥0 → ℝ≥0∞ := fun u ↦ ‖V u ω‖ₑ
  have hf : Measurable f := (measurable_section_of_isStronglyProgressive hVprog ω).enorm
  have hmeasure_le : pathVariationMeasure (fun r ↦ A (τ r ω) ω) ≤
      pathMeasure (fun s ↦ R (τ s ω)) := by
    change pathMeasure (pathVariation fun r ↦ A (τ r ω) ω) ≤ pathMeasure (fun s ↦ R (τ s ω))
    exact pathMeasure_pathVariation_le_comp_timeChange (τ := fun r ↦ τ r ω) (A := fun r ↦ A r ω)
      (hτ.mono ω) (hτ.isRightContinuous ω) hAcontω hAvarω hAflatω
  have hRflat : ∀ s' u, (∀ r < s', τ r ω ≤ u) → u ≤ τ s' ω → R u = R (τ s' ω) := by
    intro s' u hleft hu
    refine pathVariation_eq_of_const_on_Icc hu fun v hv ↦ ?_
    exact hAflatω s' v (fun r hr ↦ (hleft r hr).trans hv.1) hv.2
  have hcomp := lintegral_comp_timeChange (τ := fun r ↦ τ r ω) (x := R) (f := f)
    (hτ.mono ω) (hτ.isRightContinuous ω) hRcont hRmono hRflat hf s
  have hmono : ∫⁻ r in Set.Ioc 0 s, f (τ r ω) ∂pathVariationMeasure (fun r ↦ A (τ r ω) ω) ≤
      ∫⁻ r in Set.Ioc 0 s, f (τ r ω) ∂pathMeasure (fun s ↦ R (τ s ω)) :=
    lintegral_mono' (Measure.restrict_mono (le_refl (Set.Ioc 0 s)) hmeasure_le) le_rfl
  exact hmono.trans_eq hcomp

/-- If a nonnegative sequence is bounded by a summable sequence from some index on, and its initial
terms are finite, its total sum is finite. -/
lemma tsum_lt_top_of_eventually_le {e f : ℕ → ℝ≥0∞} {N : ℕ}
    (h : ∀ n ≥ N, e n ≤ f n) (hfin : ∀ n < N, e n < ∞) (hf : ∑' n, f n < ∞) :
    ∑' n, e n < ∞ := by
  have hbound : ∀ K : ℕ, ∑ i ∈ Finset.range K, e i ≤
      (∑ i ∈ Finset.range N, e i) + ∑' n, f n := by
    intro K
    by_cases hKN : K ≤ N
    · have hsub : Finset.range K ⊆ Finset.range N := by
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        exact lt_of_lt_of_le hx hKN
      calc ∑ i ∈ Finset.range K, e i ≤ ∑ i ∈ Finset.range N, e i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (by simp)
        _ ≤ (∑ i ∈ Finset.range N, e i) + ∑' n, f n := le_add_of_nonneg_right zero_le
    · push Not at hKN
      have hsplit : ∑ i ∈ Finset.range K, e i =
          ∑ i ∈ Finset.range N, e i + ∑ i ∈ Finset.Ico N K, e i := by
        rw [← Finset.sum_range_add_sum_Ico _ hKN.le]
      rw [hsplit]
      have hle : ∑ i ∈ Finset.Ico N K, e i ≤ ∑' n, f n := by
        calc ∑ i ∈ Finset.Ico N K, e i ≤ ∑ i ∈ Finset.Ico N K, f i :=
              Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_Ico.mp hi).1
          _ ≤ ∑' n, f n := ENNReal.sum_le_tsum _
      exact add_le_add le_rfl hle
  have hle : ∑' n, e n ≤ (∑ i ∈ Finset.range N, e i) + ∑' n, f n :=
    ENNReal.tsum_le_of_sum_range_le hbound
  have hfinite_sum : ∀ M : ℕ, M ≤ N → (∑ i ∈ Finset.range M, e i) < ∞ := by
    intro M hMN
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      exact ENNReal.add_lt_top.mpr
        ⟨ih (Nat.le_of_succ_le hMN), hfin M (lt_of_lt_of_le (Nat.lt_succ_self M) hMN)⟩
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hfinite_sum N le_rfl, hf⟩)

omit [𝓕.IsRightContinuous] in
/-- The variation process of an adapted process with almost surely continuous paths is adapted. -/
lemma adapted_pathVariation_of_ae_continuous_of_isCompleteFor [IsProbabilityMeasure P]
    (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) :
    Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A s ω) t := by
  obtain ⟨A', hA'ad, hA'prop, hA'ind⟩ :=
    exists_continuous_indistinguishable_of_ae (p := fun x : ℝ≥0 → ℝ ↦ True)
      h𝓕 hA.stronglyAdapted hAc trivial (ae_of_all _ fun _ ↦ trivial)
  have hV' : Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A' s ω) t :=
    adapted_pathVariation (fun t ↦ (hA'ad t).measurable) fun ω ↦ (hA'prop ω).1.isRightContinuous
  have hvar : Indistinguishable P (fun t ω ↦ pathVariation (fun s ↦ A s ω) t)
      (fun t ω ↦ pathVariation (fun s ↦ A' s ω) t) := by
    filter_upwards [hA'ind] with ω hω
    intro t
    rw [show (fun s ↦ A s ω) = fun s ↦ A' s ω from funext hω]
  intro t
  have hstrong : StronglyMeasurable[𝓕 t] (fun ω ↦ pathVariation (fun s ↦ A s ω) t) :=
    stronglyMeasurable_of_ae_eq h𝓕 (hV' t).stronglyMeasurable
      (by filter_upwards [hvar] with ω hω; exact (hω t).symm)
  exact hstrong.measurable

/-- On `Set.Iic t × Ω`, a right-continuous process measurable at each time is jointly measurable. -/
private lemma measurable_uncurry_isRightContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {f : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hm : ∀ s ≤ t, Measurable[mΩ] (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable[Subtype.instMeasurableSpace.prod mΩ] (fun p : Set.Iic t × Ω ↦ f p.1 p.2) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ≥0,
      ∀ k n, c k n = min t (((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨a, ham, ha⟩ : ∃ a : ℕ → ℝ≥0 → ℕ, (∀ k, Measurable (a k)) ∧
      ∀ k s, a k s = ⌊((k : ℝ≥0) + 1) * s⌋₊ :=
    ⟨fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊,
      fun k ↦ Nat.measurable_floor.comp (measurable_id.const_mul _), fun _ _ ↦ rfl⟩
  have h1 (k : ℕ) : Measurable fun p : Set.Iic t × Ω ↦ f (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ f (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦
        hm (c k n) ((hc k n).trans_le (min_le_left _ _))
    have h' : Measurable fun p : Set.Iic t × Ω ↦ (a k p.1, p.2) :=
      ((ham k).comp (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd
    exact h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨⟨s, hs⟩, ω⟩ := p
  have hs' : s ≤ t := hs
  change Tendsto (fun k ↦ f (c k (a k s)) ω) atTop (𝓝 (f s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    rw [hc, ha]
    refine le_min hs' ((le_div_iff₀ (by positivity)).2 ?_)
    rw [mul_comm]
    exact (Nat.lt_floor_add_one _).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [hc, ha]
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity), add_mul s, one_div_mul_cancel hk, mul_comm s]
    exact add_le_add (Nat.floor_le zero_le) le_rfl
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)

omit [𝓕.IsRightContinuous] in
/-- A finite time change is jointly measurable in time and probability. -/
lemma measurable_uncurry_timeChange (hτ : IsFiniteTimeChange 𝓕 τ) :
    Measurable (Function.uncurry τ) := by
  classical
  let t : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ Set.Iic (n : ℝ≥0) ×ˢ Set.univ
  have htm : ∀ n, MeasurableSet (t n) := fun n ↦
    (measurableSet_Iic (α := ℝ≥0) (a := (n : ℝ≥0))).prod MeasurableSet.univ
  have hT : (Set.univ : Set (ℝ≥0 × Ω)) ⊆ ⋃ n, t n := by
    intro p _
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact Set.mem_iUnion.2 ⟨n, ⟨hn, trivial⟩⟩
  have htU : (⋃ n : ℕ, t n) = Set.univ := Set.eq_univ_of_univ_subset hT
  have hfm : ∀ n, Measurable fun q : t n ↦ (τ q.val.1 q.val.2 : ℝ) := by
    intro n
    have hIic : Measurable[Subtype.instMeasurableSpace.prod m]
        (fun p : Set.Iic (n : ℝ≥0) × Ω ↦ (τ p.1 p.2 : ℝ)) := by
      refine measurable_uncurry_isRightContinuous (mΩ := m) (t := n)
        (f := fun s ω ↦ (τ s ω : ℝ)) ?_ ?_
      · intro s _
        exact (measurable_timeChange hτ s).coe_nnreal_real
      · intro ω
        exact (hτ.isRightContinuous ω).continuous_comp NNReal.continuous_coe
    let e : t n → Set.Iic (n : ℝ≥0) × Ω := fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
    have he : Measurable e := by
      refine Measurable.prodMk ?_ ?_
      · exact Measurable.subtype_mk (measurable_fst.comp measurable_subtype_coe)
          (h := fun q : t n ↦ q.property.1)
      · exact measurable_snd.comp measurable_subtype_coe
    simpa only [Function.comp_def, e] using hIic.comp he
  have hlift : Measurable (Set.liftCover t (fun n (q : t n) ↦ (τ q.val.1 q.val.2 : ℝ))
      (fun _ _ _ _ _ ↦ rfl) htU) :=
    measurable_liftCover t htm (fun n (q : t n) ↦ (τ q.val.1 q.val.2 : ℝ)) hfm
      (fun _ _ _ _ _ ↦ rfl) htU
  have heq : Set.liftCover t (fun n (q : t n) ↦ (τ q.val.1 q.val.2 : ℝ))
      (fun _ _ _ _ _ ↦ rfl) htU = fun p : ℝ≥0 × Ω ↦ (τ p.1 p.2 : ℝ) := by
    funext p
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    have hp : p ∈ t n := ⟨hn, trivial⟩
    have h := Set.liftCover_of_mem (S := t) (f := fun n (q : t n) ↦ (τ q.val.1 q.val.2 : ℝ))
      (hf := fun _ _ _ _ _ ↦ rfl) (hS := htU) (i := n) hp
    exact h
  have hreal : Measurable fun p : ℝ≥0 × Ω ↦ (τ p.1 p.2 : ℝ) := by
    rw [← heq]
    exact hlift
  exact measurable_coe_nnreal_real_iff.mp hreal

/-- The elementary integral of an elementary step process commutes with a finite time change,
almost surely and simultaneously for all times. -/
lemma stepProcess_integral_comp_timeChange_ae (hτ : IsFiniteTimeChange 𝓕 τ)
    {X : ℝ≥0 → Ω → ℝ} (hXflat : IsTimeChangeFlat P τ X)
    (W : StepProcess 𝓕) (hW : W.IsElementary) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, W.integral X (τ s ω) ω =
      (timeChangeStepProcess hτ W hW).integral (fun s ω ↦ X (τ s ω) ω) s ω := by
  filter_upwards [hXflat] with ω hω
  intro s
  exact stepProcess_integral_comp_timeChange hτ (fun r u hleft hu ↦ hω r u hleft hu) W hW s

end TimeChangeErrors

end Kallenberg.Internal.StochasticCalculus
