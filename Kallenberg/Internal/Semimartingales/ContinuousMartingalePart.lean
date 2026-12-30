/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.CompensatedJumpSums
public import Kallenberg.Internal.Semimartingales.MartingaleOrthogonality
public import Kallenberg.Internal.Semimartingales.BoundedJumpDecomposition
public import Kallenberg.Internal.Semimartingales.MartingaleJumpSquares
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.FiniteVariationCovariation
public import Kallenberg.Internal.Semimartingales.ContinuousSemimartingaleParts
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.Cutoffs
public import Kallenberg.Internal.Semimartingales.ElementaryInequalities
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumps
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.Semimartingales.PredictableJumps
public import Kallenberg.Internal.Semimartingales.GluedProcesses

/-! # The continuous martingale part: existence and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.MartingaleParts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

universe u

namespace Kallenberg.Internal.Semimartingales

section CompensatedJumpInequality

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma pathJump_stoppedProcess_apply_eq {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcad : IsCadlag fun s ↦ X s ω) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    pathJump (fun s ↦ stoppedProcess X τ s ω) t =
      if (t : WithTop ℝ≥0) ≤ τ ω then pathJump (fun s ↦ X s ω) t else 0 :=
  pathJump_stoppedPath hcad τ t

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tsum_mul_sub {ι : Type*} {f g h : ι → ℝ}
    (hg : Summable fun i => f i * g i) (hh : Summable fun i => f i * h i) :
    (∑' i, f i * (g i - h i)) = (∑' i, f i * g i) - (∑' i, f i * h i) := by
  calc (∑' i, f i * (g i - h i)) = ∑' i, (f i * g i - f i * h i) := by
        refine tsum_congr fun i => ?_; ring
    _ = _ := hg.tsum_sub hh

private lemma aemeasurable_tsum_sq_pathJump_of_finite (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hXad : Adapted 𝓕 X) (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hfin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑' s : Set.Iic t,
      ‖pathJump (fun r ↦ X r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞) :
    AEMeasurable (fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2) P := by
  let G : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal
    (∑' s : Set.Iic (m : ℝ≥0), (pathJump (fun r ↦ X r ω) (s : ℝ≥0)) ^ 2)
  have hGmeas : ∀ m, Measurable (G m) := by
    intro m
    exact Measurable.ennreal_ofReal (((adapted_tsum_sq_pathJump h𝓕 hXad hXcad hfin).1
      (m : ℝ≥0)).mono (𝓕.le _) le_rfl)
  have hEq : (fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2) =ᵐ[P]
      fun ω ↦ ⨆ m, G m ω := by
    filter_upwards [hfin] with ω hω
    rw [tsum_eq_iSup_tsum_Iic_natCast]
    refine iSup_congr fun m ↦ ?_
    have hs := ENNReal.summable_toReal (hω (m : ℝ≥0)).ne
    have hsumm_sq : Summable fun s : Set.Iic (m : ℝ≥0) ↦
        (pathJump (fun r ↦ X r ω) (s : ℝ≥0)) ^ 2 := by
      refine hs.congr fun s ↦ ?_
      rw [enorm_sq_eq_ofReal_sq,
        ENNReal.toReal_ofReal (sq_nonneg _)]
    change (∑' s : Set.Iic (m : ℝ≥0), ‖pathJump (fun r ↦ X r ω) (s : ℝ≥0)‖ₑ ^ 2) =
      ENNReal.ofReal (∑' s : Set.Iic (m : ℝ≥0), (pathJump (fun r ↦ X r ω) (s : ℝ≥0)) ^ 2)
    rw [tsum_enorm_sq_eq_ofReal_tsum hsumm_sq]
  exact (aemeasurable_congr hEq).2 (Measurable.iSup hGmeas).aemeasurable

private lemma aemeasurable_tsum_sq_pathJump (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hXad : Adapted 𝓕 X) (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXfv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ) :
    AEMeasurable (fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2) P :=
  aemeasurable_tsum_sq_pathJump_of_finite h𝓕 hXad hXcad
    (ae_tsum_sq_pathJump_lt_top hXfv hXcad)

private lemma integrable_tsum_sq_pathJump_of_lintegral_lt_top (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hXad : Adapted 𝓕 X) (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXfv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ)
    (hint : ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2 ∂P < ∞) :
    Integrable (fun ω ↦ ∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2) P := by
  have hmeas := aemeasurable_tsum_sq_pathJump h𝓕 hXad hXcad hXfv
  have hfin : ∀ᵐ ω ∂P, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2 < ∞ :=
    ae_lt_top' hmeas hint.ne
  have hsumm : ∀ᵐ ω ∂P, Summable fun s : ℝ≥0 ↦ (pathJump (fun r ↦ X r ω) s) ^ 2 := by
    filter_upwards [hfin] with ω hω
    have hs := ENNReal.summable_toReal hω.ne
    refine hs.congr fun s ↦ ?_
    rw [enorm_sq_eq_ofReal_sq,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  have hof : ∀ᵐ ω ∂P, ENNReal.ofReal (∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2) =
      ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2 := by
    filter_upwards [hsumm] with ω hω
    rw [tsum_enorm_sq_eq_ofReal_tsum hω]
  have hrealEq : (fun ω ↦ ∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2) =ᵐ[P]
      fun ω ↦ (∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2).toReal := by
    filter_upwards [hof, hfin] with ω h1 h2
    rw [← h1, ENNReal.toReal_ofReal (tsum_nonneg fun s ↦ sq_nonneg _)]
  have hmreal : AEMeasurable (fun ω ↦ ∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2) P :=
    (aemeasurable_congr hrealEq).2 hmeas.ennreal_toReal
  refine ⟨hmreal.aestronglyMeasurable, ?_⟩
  change (∫⁻ ω, ‖∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2‖ₑ ∂P) < ∞
  rw [lintegral_congr_ae (show (fun ω ↦ ‖∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2‖ₑ) =ᵐ[P]
      fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2 from by
    filter_upwards [hof] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun s ↦ sq_nonneg _), hω])]
  exact hint

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma lintegral_tsum_sq_pathJump_eq_ofReal_integral {X : ℝ≥0 → Ω → ℝ}
    (hsumm : ∀ᵐ ω ∂P, Summable fun s : ℝ≥0 ↦ (pathJump (fun r ↦ X r ω) s) ^ 2)
    (hint : Integrable (fun ω ↦ ∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2) P) :
    (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ X r ω) s‖ₑ ^ 2 ∂P) =
      ENNReal.ofReal (∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ X r ω) s) ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (hsumm.mono fun ω _ ↦ tsum_nonneg fun s ↦ sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hsumm] with ω hω
  rw [tsum_enorm_sq_eq_ofReal_tsum hω]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma summable_ite_le_of_summable_Iic {n : ℝ≥0} {τ : WithTop ℝ≥0}
    (hτ : τ ≤ (n : WithTop ℝ≥0)) {f : ℝ≥0 → ℝ}
    (hf : Summable fun s : Set.Iic n ↦ f (s : ℝ≥0)) :
    Summable fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ then f s else 0 := by
  classical
  have h1 : Summable ((Set.Iic n).indicator f) := summable_subtype_iff_indicator.1 hf
  have h2 := h1.indicator {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ}
  refine h2.congr fun s ↦ ?_
  by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ
  · have hsn' : s ≤ n := by exact_mod_cast hsτ.trans hτ
    have hsn : s ∈ Set.Iic n := hsn'
    rw [Set.indicator_of_mem (s := {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ}) hsτ,
      Set.indicator_of_mem hsn, ite_eq_left hsτ]
  · rw [Set.indicator_of_notMem (s := {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ}) hsτ,
      ite_eq_right hsτ]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tsum_ite_le_eq_tsum_Iic {n : ℝ≥0} {τ : WithTop ℝ≥0}
    (hτ : τ ≤ (n : WithTop ℝ≥0)) (f : ℝ≥0 → ℝ) :
    (∑' s : ℝ≥0, if (s : WithTop ℝ≥0) ≤ τ then f s else 0) =
      ∑' s : Set.Iic n, if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ then f (s : ℝ≥0) else 0 := by
  classical
  rw [tsum_subtype (Set.Iic n) (fun s ↦ if (s : WithTop ℝ≥0) ≤ τ then f s else 0)]
  refine tsum_congr fun s ↦ ?_
  by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ
  · have hsn' : s ≤ n := by exact_mod_cast hsτ.trans hτ
    have hsn : s ∈ Set.Iic n := hsn'
    rw [ite_eq_left hsτ, Set.indicator_of_mem hsn, ite_eq_left hsτ]
  · rw [ite_eq_right hsτ]
    by_cases hsn : s ∈ Set.Iic n
    · rw [Set.indicator_of_mem hsn, ite_eq_right hsτ]
    · rw [Set.indicator_of_notMem hsn]

/-- Step for [kallenberg2021], Theorem 20.14: if `B` has locally integrable variation and `A` is its
signed compensator, the total squared jumps of `B - A` are bounded in expectation by those of `B`.
-/
theorem lintegral_tsum_sq_pathJump_sub_compensator_le (h𝓕 : 𝓕.IsCompleteFor P)
    {B A : ℝ≥0 → Ω → ℝ} (hBad : Adapted 𝓕 B)
    (hBliv : HasLocallyIntegrableVariation 𝓕 P B) (hA : IsSignedCompensator 𝓕 P B A) :
    (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω - A r ω) s‖ₑ ^ 2 ∂P) ≤
      ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 ∂P := by
  classical
  by_cases htop : (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 ∂P) = ∞
  · rw [htop]
    exact le_top
  have hfin : (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 ∂P) < ∞ :=
    lt_top_iff_ne_top.2 htop
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - A t ω
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathJump (fun r ↦ A r ω) t
  have hBcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω := hA.isCadlag
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := hA.isCadlag_compensator
  have hDlm : IsLocalMartingale 𝓕 P D := hA.isLocalMartingale
  have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω := by
    filter_upwards [hBcad, hAcad] with ω h1 h2 using h1.fun_sub h2
  have hDsem : IsSemimartingale 𝓕 P D :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 D hDlm hDcad
  have hAad : Adapted 𝓕 A := adapted_of_isPredictableProcess h𝓕 hA.isPredictableProcess
  have hV : IsLocallyBoundedPredictable 𝓕 P V :=
    isLocallyBoundedPredictable_pathJump h𝓕 hA.isPredictableProcess hAcad
  obtain ⟨J, hJ⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hDsem hV).1
  have hJlm : IsLocalMartingale 𝓕 P J := isLocalMartingale_predictableIntegral h𝓕 hDlm hJ
  have hJsemi : IsSemimartingale 𝓕 P J :=
    (exists_isPredictableIntegral_and_unique h𝓕 hDsem hV).2.2 J hJ |>.1
  obtain ⟨JM, JA, hJdec⟩ := hJsemi
  have hJcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ J t ω := by
    filter_upwards [hJdec.indistinguishable, hJdec.isCadlag_martingale,
      hJdec.isCadlag_variation] with ω heq hmc hac
    rw [show (fun t ↦ J t ω) = fun t ↦ JM t ω + JA t ω from funext heq]
    exact hmc.fun_add hac
  have hJrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ J t ω := hJcad.mono fun ω h ↦ h.isRightContinuous
  have hJ0 : ∀ᵐ ω ∂P, J 0 ω = 0 :=
    (exists_isPredictableIntegral_and_unique h𝓕 hDsem hV).2.2 J hJ |>.2
  have hJsum : Indistinguishable P J fun t ω ↦
      ∑' s : Set.Iic t, V s ω * pathJump (fun r ↦ D r ω) (s : ℝ≥0) :=
    (isPredictableIntegral_pathJump h𝓕 hDsem hA.isPredictableProcess hAcad
      hA.hasLocallyIntegrableVariation.hasLocallyFiniteVariation J).2.1 hJ
  obtain ⟨σ, hσ, hσmart⟩ := hJlm.exists_localizing
  obtain ⟨ρ, hρ, hρbound⟩ := hV.exists_localizing
  obtain ⟨υ, hυ, hυint⟩ := hA.hasLocallyIntegrableVariation.exists_localizing
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦
    min (min (min (σ n ω) (ρ n ω)) (υ n ω)) (((n : ℝ≥0) : WithTop ℝ≥0))
  have hτ : IsLocalizingSequence 𝓕 τ P :=
    ((hσ.min hρ).min hυ).min (isLocalizingSequence_natCast 𝓕 P)
  have hτleσ (n : ℕ) (ω : Ω) : τ n ω ≤ σ n ω := by
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτleρ (n : ℕ) (ω : Ω) : τ n ω ≤ ρ n ω := by
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτleυ (n : ℕ) (ω : Ω) : τ n ω ≤ υ n ω := by
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hτlen (n : ℕ) (ω : Ω) : τ n ω ≤ (((n : ℝ≥0) : WithTop ℝ≥0)) := min_le_right _ _
  have hJmartσ (n : ℕ) : Martingale (stoppedProcess J (σ n)) 𝓕 P := by
    refine Martingale.congr_ae h𝓕 (hσmart n) ?_
    intro t
    filter_upwards [hJ0] with ω h0
    simp [h0]
  have hJmart (n : ℕ) : Martingale (stoppedProcess J (τ n)) 𝓕 P := by
    have hm := martingale_stoppedProcess_sub_initial_of_le h𝓕 hJrc (hσmart n)
      (hτ.isStoppingTime n) (hτleσ n)
    refine Martingale.congr_ae h𝓕 hm ?_
    intro t
    filter_upwards [hJ0] with ω h0
    simp [h0]
  have hBstop_ad (n : ℕ) : Adapted 𝓕 (stoppedProcess B (τ n)) :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hBad t).stronglyMeasurable)
      (hBcad.mono fun ω h ↦ h.isRightContinuous) (hτ.isStoppingTime n)).adapted
  have hAstop_ad (n : ℕ) : Adapted 𝓕 (stoppedProcess A (τ n)) :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hAad t).stronglyMeasurable)
      (hAcad.mono fun ω h ↦ h.isRightContinuous) (hτ.isStoppingTime n)).adapted
  have hDstop_ad (n : ℕ) : Adapted 𝓕 (stoppedProcess D (τ n)) :=
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 hDlm.stronglyAdapted
      (hDcad.mono fun ω h ↦ h.isRightContinuous) (hτ.isStoppingTime n)).adapted
  have hBstop_cad (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ stoppedProcess B (τ n) t ω :=
    hBcad.mono fun ω h ↦ isCadlag_stoppedPath h
  have hAstop_cad (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ stoppedProcess A (τ n) t ω :=
    hAcad.mono fun ω h ↦ isCadlag_stoppedPath h
  have hDstop_cad (n : ℕ) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ stoppedProcess D (τ n) t ω :=
    hDcad.mono fun ω h ↦ isCadlag_stoppedPath h
  have hBstop_fv (n : ℕ) : ∀ᵐ ω ∂P,
      LocallyBoundedVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ :=
    hBliv.hasLocallyFiniteVariation.mono fun ω h ↦ locallyBoundedVariationOn_stoppedPath h
  have hAstop_fv (n : ℕ) : ∀ᵐ ω ∂P,
      LocallyBoundedVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ :=
    hA.hasLocallyIntegrableVariation.hasLocallyFiniteVariation.mono fun ω h ↦
      locallyBoundedVariationOn_stoppedPath h
  have hDfv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ :=
    hasLocallyFiniteVariation_sub hBliv.hasLocallyFiniteVariation
      hA.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hDstop_fv (n : ℕ) : ∀ᵐ ω ∂P,
      LocallyBoundedVariationOn (fun t ↦ stoppedProcess D (τ n) t ω) Set.univ :=
    hDfv.mono fun ω h ↦ locallyBoundedVariationOn_stoppedPath h
  have hBabs (n : ℕ) : ∀ᵐ ω ∂P,
      Summable fun s : ℝ≥0 ↦ |pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s| := by
    filter_upwards [hBliv.hasLocallyFiniteVariation, hBcad] with ω hfv hcad
    have hs := summable_abs_pathJump hfv hcad.isRightContinuous (n : ℝ≥0)
    have hi : Summable (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then
        |pathJump (fun r ↦ B r ω) s| else 0) :=
      summable_ite_le_of_summable_Iic (n := (n : ℝ≥0)) (τ := τ n ω)
        (f := fun s ↦ |pathJump (fun r ↦ B r ω) s|) (hτlen n ω) hs
    refine hi.congr fun s ↦ ?_
    rw [pathJump_stoppedProcess_apply_eq hcad (τ n) s]
    split_ifs <;> simp
  have hAabs (n : ℕ) : ∀ᵐ ω ∂P,
      Summable fun s : ℝ≥0 ↦ |pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s| := by
    filter_upwards [hA.hasLocallyIntegrableVariation.hasLocallyFiniteVariation, hAcad] with ω hfv hcad
    have hs := summable_abs_pathJump hfv hcad.isRightContinuous (n : ℝ≥0)
    have hi : Summable (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then
        |pathJump (fun r ↦ A r ω) s| else 0) :=
      summable_ite_le_of_summable_Iic (n := (n : ℝ≥0)) (τ := τ n ω)
        (f := fun s ↦ |pathJump (fun r ↦ A r ω) s|) (hτlen n ω) hs
    refine hi.congr fun s ↦ ?_
    rw [pathJump_stoppedProcess_apply_eq hcad (τ n) s]
    split_ifs <;> simp
  have hJcross (n : ℕ) :
      (fun ω ↦ ∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
        pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) =ᵐ[P]
        fun ω ↦ stoppedProcess J (τ n) (n : ℝ≥0) ω := by
    filter_upwards [hJsum, hAcad, hDcad] with ω hJω hAc hDc
    let T : ℝ≥0 := (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ n ω)).untopA
    calc
      (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
          pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) =
          ∑' s : ℝ≥0, if (s : WithTop ℝ≥0) ≤ τ n ω then V s ω *
            pathJump (fun r ↦ D r ω) s else 0 := by
        refine tsum_congr fun s ↦ ?_
        rw [pathJump_stoppedProcess_apply_eq hAc (τ n) s, pathJump_stoppedProcess_apply_eq hDc (τ n) s]
        split_ifs <;> simp [V]
      _ = ∑' s : Set.Iic (n : ℝ≥0), if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω then
            V (s : ℝ≥0) ω * pathJump (fun r ↦ D r ω) (s : ℝ≥0) else 0 :=
          tsum_ite_le_eq_tsum_Iic (hτlen n ω) _
      _ = ∑' s : Set.Iic T, V (s : ℝ≥0) ω * pathJump (fun r ↦ D r ω) (s : ℝ≥0) :=
          tsum_Iic_ite_le (n : ℝ≥0) (τ n ω)
            (fun s ↦ V s ω * pathJump (fun r ↦ D r ω) s)
      _ = J T ω := (hJω T).symm
      _ = stoppedProcess J (τ n) (n : ℝ≥0) ω := rfl
  have hCrossInt (n : ℕ) : Integrable (fun ω ↦
      ∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
        pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) P :=
    ((hJmart n).integrable (n : ℝ≥0)).congr (hJcross n).symm
  have hCrossZero (n : ℕ) : ∫ ω,
      ∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
        pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s ∂P = 0 := by
    rw [integral_congr_ae (hJcross n)]
    have hset := (hJmart n).setIntegral_eq (i := 0) (j := (n : ℝ≥0))
      (zero_le (a := (n : ℝ≥0))) MeasurableSet.univ
    simp only [setIntegral_univ] at hset
    rw [← hset]
    have hzero : (fun ω ↦ stoppedProcess J (τ n) 0 ω) =ᵐ[P] 0 := by
      filter_upwards [hJ0] with ω h0
      simp [stoppedProcess, h0]
    rw [integral_congr_ae hzero]
    simp
  have hlocal (n : ℕ) :
      (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s‖ₑ ^ 2 ∂P) ≤
        ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2 ∂P := by
    obtain ⟨C, hC⟩ := hρbound n
    have hAbound : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        |pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s| ≤ |C| := by
      filter_upwards [hC, hAcad] with ω hCω hAc s
      rw [pathJump_stoppedProcess_apply_eq hAc (τ n) s]
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ n ω
      · rw [ite_eq_left hs]
        by_cases hs0 : s = 0
        · subst s
          simp [Kallenberg.Internal.Compensator.pathJump_zero]
        · have hspos : 0 < s := lt_of_le_of_ne zero_le (Ne.symm hs0)
          exact (hCω s hspos (hs.trans (hτleρ n ω))).trans (le_abs_self C)
      · rw [ite_eq_right hs]
        simp
    have hBenn :
        (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2 ∂P) ≤
          ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hBcad] with ω hcad
      refine ENNReal.tsum_le_tsum fun s ↦ ?_
      rw [pathJump_stoppedProcess_apply_eq hcad (τ n) s]
      split_ifs <;> simp
    have hBint : Integrable (fun ω ↦
        ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2) P :=
      integrable_tsum_sq_pathJump_of_lintegral_lt_top h𝓕 (hBstop_ad n) (hBstop_cad n)
        (hBstop_fv n) (lt_of_le_of_lt hBenn hfin)
    have hAvar : ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (hυint n)
      exact eVariationOn_stoppedProcess_mono (hτleυ n ω)
    have hAenn : (∫⁻ ω, ∑' s : ℝ≥0,
        ‖pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s‖ₑ ^ 2 ∂P) ≤
        ‖C‖ₑ * ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P := by
      rw [← lintegral_const_mul' ‖C‖ₑ _ (enorm_ne_top (x := C))]
      refine lintegral_mono_ae ?_
      filter_upwards [hAcad, hAbound] with ω hAc ha
      calc
        (∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s‖ₑ ^ 2) ≤
            ∑' s : ℝ≥0, ‖C‖ₑ * ‖pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s‖ₑ := by
          refine ENNReal.tsum_le_tsum fun s ↦ ?_
          calc
            ‖pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s‖ₑ ^ 2 =
                ENNReal.ofReal (|pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s| ^ 2) := by
              rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
            _ ≤ ENNReal.ofReal (|C| * |pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s|) := by
              exact ENNReal.ofReal_le_ofReal (by
                have h := ha s
                nlinarith [abs_nonneg (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s), abs_nonneg C])
            _ = ‖C‖ₑ * ‖pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s‖ₑ := by
              rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
                ENNReal.ofReal_mul (abs_nonneg C)]
        _ = ‖C‖ₑ * ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s‖ₑ :=
          ENNReal.tsum_mul_left
        _ ≤ ‖C‖ₑ * eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ := by
          gcongr
          exact tsum_enorm_pathJump_le_eVariationOn (isCadlag_stoppedPath hAc)
    have hAint : Integrable (fun ω ↦
        ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2) P :=
      integrable_tsum_sq_pathJump_of_lintegral_lt_top h𝓕 (hAstop_ad n) (hAstop_cad n)
        (hAstop_fv n) (lt_of_le_of_lt hAenn (ENNReal.mul_lt_top (enorm_lt_top (x := C)) hAvar))
    have hBsq : ∀ᵐ ω ∂P, Summable fun s : ℝ≥0 ↦
        (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2 :=
      (hBabs n).mono fun ω h ↦ summable_sq_of_summable_abs h
    have hAsq : ∀ᵐ ω ∂P, Summable fun s : ℝ≥0 ↦
        (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2 :=
      (hAabs n).mono fun ω h ↦ summable_sq_of_summable_abs h
    have hCrossSumm : ∀ᵐ ω ∂P, Summable fun s : ℝ≥0 ↦
        pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
          pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s := by
      filter_upwards [hBabs n, hAabs n, hAbound, hBcad, hAcad] with ω hb hbA ha hBc hAc
      have hDpath : ∀ s : ℝ≥0, pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s =
          pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s -
            pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s := by
        intro s
        have hfun : (fun r ↦ stoppedProcess D (τ n) r ω) = fun r ↦
            stoppedProcess B (τ n) r ω - stoppedProcess A (τ n) r ω := by
          funext r
          rfl
        rw [hfun]
        exact pathJump_sub_of_isCadlag (isCadlag_stoppedPath hBc) (isCadlag_stoppedPath hAc) s
      have hb' : Summable fun s : ℝ≥0 ↦
          |pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s -
            pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s| := by
        exact Summable.of_norm_bounded (hb.add hbA) fun s ↦ by
          simpa only [Real.norm_eq_abs, abs_abs] using
            abs_sub (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s)
              (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s)
      refine Summable.of_norm_bounded (hb'.mul_left |C|) fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, hDpath]
      exact mul_le_mul_of_nonneg_right (ha s) (abs_nonneg _)
    have hABsumm : ∀ᵐ ω ∂P, Summable fun s : ℝ≥0 ↦
        pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s *
          pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s := by
      filter_upwards [hCrossSumm, hAsq, hBcad, hAcad] with ω hab ha hBc hAc
      have hDpath : ∀ s : ℝ≥0, pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s =
          pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s -
            pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s := by
        intro s
        change pathJump (fun r ↦ stoppedProcess B (τ n) r ω - stoppedProcess A (τ n) r ω) s = _
        exact pathJump_sub_of_isCadlag (isCadlag_stoppedPath hBc) (isCadlag_stoppedPath hAc) s
      have hs := hab.add ha
      refine hs.congr fun s ↦ ?_
      rw [hDpath]
      ring
    have hpt : ∀ᵐ ω ∂P,
        (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2) =
          (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2) -
            2 * (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
              pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) -
            (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2) := by
      filter_upwards [hBsq, hAsq, hCrossSumm, hABsumm, hBcad, hAcad] with ω hb ha had hab hBc hAc
      have hDpath : ∀ s : ℝ≥0, pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s =
          pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s -
            pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s := by
        intro s
        change pathJump (fun r ↦ stoppedProcess B (τ n) r ω - stoppedProcess A (τ n) r ω) s = _
        exact pathJump_sub_of_isCadlag (isCadlag_stoppedPath hBc) (isCadlag_stoppedPath hAc) s
      have hsq : (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2) =
          (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2) -
            2 * (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s *
              pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) +
            (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2) := by
        rw [show (fun s : ℝ≥0 ↦ (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2) =
            fun s ↦ (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s -
              pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2 from funext fun s ↦ by rw [hDpath s]]
        exact tsum_sub_sq hb ha hab
      have hmul : (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
          pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) =
          (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
            pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) -
          ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2 := by
        have hab' : Summable fun s : ℝ≥0 ↦ pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
            pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s := hab.congr fun s ↦ by ring
        have hmul' := tsum_mul_sub (f := fun s : ℝ≥0 ↦ pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s)
          (g := fun s ↦ pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s)
          (h := fun s ↦ pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) hab'
          (by simpa only [pow_two] using ha)
        rw [show (fun s : ℝ≥0 ↦ pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
            (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s -
              pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s)) =
            fun s ↦ pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
              pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s from funext fun s ↦ by rw [hDpath s]] at hmul'
        simpa only [pow_two] using hmul'
      have hcomm : (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
          pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) =
          ∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s *
            pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s :=
        tsum_congr fun s ↦ by ring
      rw [hcomm] at hmul
      rw [hsq]
      linarith
    have hDint : Integrable (fun ω ↦
        ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2) P :=
      ((hBint.sub ((hCrossInt n).const_mul 2)).sub hAint).congr
        (hpt.mono fun ω h ↦ h.symm)
    have hDsq : ∀ᵐ ω ∂P, Summable fun s : ℝ≥0 ↦
        (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2 := by
      filter_upwards [hBsq, hAsq, hCrossSumm, hBcad, hAcad] with ω hb ha hab hBc hAc
      have hDpath : ∀ s : ℝ≥0, pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s =
          pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s -
            pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s := by
        intro s
        change pathJump (fun r ↦ stoppedProcess B (τ n) r ω - stoppedProcess A (τ n) r ω) s = _
        exact pathJump_sub_of_isCadlag (isCadlag_stoppedPath hBc) (isCadlag_stoppedPath hAc) s
      have hs := (hb.sub (hab.mul_left 2)).sub ha
      refine hs.congr fun s ↦ ?_
      rw [hDpath]
      ring
    have hreal : ∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2 ∂P =
        (∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2 ∂P) -
          ∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2 ∂P := by
      calc
        (∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2 ∂P) =
            ∫ ω, (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2) -
              2 * (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
                pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) -
              (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2) ∂P :=
          integral_congr_ae hpt
        _ = (∫ ω, (∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2) -
              2 * (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
                pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ∂P) -
              ∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2 ∂P :=
          integral_sub (hBint.sub ((hCrossInt n).const_mul 2)) hAint
        _ = ((∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2 ∂P) -
              ∫ ω, 2 * (∑' s : ℝ≥0, pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s *
                pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ∂P) -
              ∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2 ∂P := by
          rw [integral_sub hBint ((hCrossInt n).const_mul 2)]
        _ = _ := by rw [integral_const_mul, hCrossZero n]; ring
    have hreal_le : ∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s) ^ 2 ∂P ≤
        ∫ ω, ∑' s : ℝ≥0, (pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s) ^ 2 ∂P := by
      rw [hreal]
      have hnonneg : 0 ≤ ∫ ω, ∑' s : ℝ≥0,
          (pathJump (fun r ↦ stoppedProcess A (τ n) r ω) s) ^ 2 ∂P :=
        integral_nonneg fun ω ↦ tsum_nonneg fun s ↦ sq_nonneg _
      linarith
    rw [lintegral_tsum_sq_pathJump_eq_ofReal_integral hDsq hDint,
      lintegral_tsum_sq_pathJump_eq_ofReal_integral hBsq hBint]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hmeasD (n : ℕ) : AEMeasurable (fun ω ↦
      ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s‖ₑ ^ 2) P :=
    aemeasurable_tsum_sq_pathJump h𝓕 (hDstop_ad n) (hDstop_cad n) (hDstop_fv n)
  have hmeasB (n : ℕ) : AEMeasurable (fun ω ↦
      ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2) P :=
    aemeasurable_tsum_sq_pathJump h𝓕 (hBstop_ad n) (hBstop_cad n) (hBstop_fv n)
  have hmonoD : ∀ᵐ ω ∂P, Monotone fun n ↦
      ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s‖ₑ ^ 2 := by
    filter_upwards [hτ.mono, hDcad] with ω hm hc n k hnk
    refine ENNReal.tsum_le_tsum fun s ↦ ?_
    rw [pathJump_stoppedProcess_apply_eq hc (τ n) s, pathJump_stoppedProcess_apply_eq hc (τ k) s]
    by_cases hn : (s : WithTop ℝ≥0) ≤ τ n ω
    · have hk : (s : WithTop ℝ≥0) ≤ τ k ω := hn.trans (hm hnk)
      rw [ite_eq_left hn, ite_eq_left hk]
    · rw [ite_eq_right hn]
      simp
  have hmonoB : ∀ᵐ ω ∂P, Monotone fun n ↦
      ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2 := by
    filter_upwards [hτ.mono, hBcad] with ω hm hc n k hnk
    refine ENNReal.tsum_le_tsum fun s ↦ ?_
    rw [pathJump_stoppedProcess_apply_eq hc (τ n) s, pathJump_stoppedProcess_apply_eq hc (τ k) s]
    by_cases hn : (s : WithTop ℝ≥0) ≤ τ n ω
    · have hk : (s : WithTop ℝ≥0) ≤ τ k ω := hn.trans (hm hnk)
      rw [ite_eq_left hn, ite_eq_left hk]
    · rw [ite_eq_right hn]
      simp
  have hsupD : (fun ω ↦ ⨆ n, ∑' s : ℝ≥0,
      ‖pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s‖ₑ ^ 2) =ᵐ[P]
      fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2 := by
    have h := ae_iSup_tsum_ite_le_eq_tsum (f := fun s ω ↦ ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2)
      hτ.mono hτ.tendsto_top
    filter_upwards [h, hDcad] with ω h hc
    calc
      (⨆ n, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s‖ₑ ^ 2) =
          ⨆ n, ∑' s : ℝ≥0, if (s : WithTop ℝ≥0) ≤ τ n ω then
            ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2 else 0 := by
        refine iSup_congr fun n ↦ tsum_congr fun s ↦ ?_
        rw [pathJump_stoppedProcess_apply_eq hc (τ n) s]
        split_ifs <;> simp
      _ = _ := h
  have hsupB : (fun ω ↦ ⨆ n, ∑' s : ℝ≥0,
      ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2) =ᵐ[P]
      fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 := by
    have h := ae_iSup_tsum_ite_le_eq_tsum (f := fun s ω ↦ ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2)
      hτ.mono hτ.tendsto_top
    filter_upwards [h, hBcad] with ω h hc
    calc
      (⨆ n, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2) =
          ⨆ n, ∑' s : ℝ≥0, if (s : WithTop ℝ≥0) ≤ τ n ω then
            ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 else 0 := by
        refine iSup_congr fun n ↦ tsum_congr fun s ↦ ?_
        rw [pathJump_stoppedProcess_apply_eq hc (τ n) s]
        split_ifs <;> simp
      _ = _ := h
  change (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2 ∂P) ≤ _
  calc
    (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2 ∂P) =
        ∫⁻ ω, ⨆ n, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s‖ₑ ^ 2 ∂P :=
      lintegral_congr_ae hsupD.symm
    _ = ⨆ n, ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess D (τ n) r ω) s‖ₑ ^ 2 ∂P :=
      lintegral_iSup' hmeasD hmonoD
    _ ≤ ⨆ n, ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2 ∂P :=
      iSup_le fun n ↦ (hlocal n).trans (le_iSup (fun k ↦ ∫⁻ ω,
        ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ k) r ω) s‖ₑ ^ 2 ∂P) n)
    _ = ∫⁻ ω, ⨆ n, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ stoppedProcess B (τ n) r ω) s‖ₑ ^ 2 ∂P :=
      (lintegral_iSup' hmeasB hmonoB).symm
    _ = ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 ∂P :=
      lintegral_congr_ae hsupB

/-- The sum of the large parts of the jumps of `M` up to time `t`. -/
private noncomputable def largeJumps (c : ℝ) (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' s : Set.Iic t, largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))

private lemma largeJumps_zero (c : ℝ) (M : ℝ≥0 → Ω → ℝ) (ω : Ω) : largeJumps c M 0 ω = 0 :=
  tsum_Iic_zero (f := fun s ↦ largePart c (pathJump (fun r ↦ M r ω) s)) (by simp [Kallenberg.Internal.Compensator.pathJump_zero, largePart])

private lemma largeJumps_spec (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c : ℝ} (hc : 0 < c) :
    Adapted 𝓕 (largeJumps c M) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ largeJumps c M t ω) ∧
      HasLocallyFiniteVariation P (largeJumps c M) ∧
        ∀ᵐ ω ∂P, ∀ t, pathJump (fun r ↦ largeJumps c M r ω) t = largePart c (pathJump (fun r ↦ M r ω) t) :=
  adapted_tsum_comp_pathJump h𝓕 (fun t ↦ (hM.stronglyAdapted t).measurable) hcad (continuous_largePart c)
    (eventually_largePart_eq_zero hc)

private lemma exists_compensated_largePart (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P (largeJumps c M) B ∧ HasLocallyIntegrableVariation 𝓕 P (largeJumps c M) ∧
      ∀ᵐ ω ∂P, ∀ t, |pathJump (fun r ↦ M r ω - (largeJumps c M r ω - B r ω)) t| ≤ c := by
  obtain ⟨hAa, hAc, hAv, hAj⟩ := largeJumps_spec h𝓕 hM hcad hc
  set A : ℝ≥0 → Ω → ℝ := largeJumps c M with hA
  have hAi : HasLocallyIntegrableVariation 𝓕 P A := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hAa hAc hAv hM hcad
      (isLocalizingSequence_const_top 𝓕 P) (C := fun _ ↦ 1) ?_
    filter_upwards [hAj] with ω h1 n t _ _
    rw [h1 t]
    linarith [abs_largePart_le c (pathJump (fun s ↦ M s ω) t)]
  obtain ⟨B₀, hB₀⟩ := exists_isSignedCompensator h𝓕 hAa hAc hAi
  obtain ⟨V, hV, hBV⟩ := hB₀.isPredictableProcess
  obtain ⟨B, -, hBc, hBB⟩ := exists_indistinguishable_of_ae h𝓕
    (stronglyAdapted_of_indistinguishable h𝓕 hV.stronglyAdapted hBV.symm)
    (p := fun x ↦ IsCadlag x) IsCadlag.const hB₀.isCadlag_compensator
  have hB : IsStronglyPredictable 𝓕 B :=
    isStronglyPredictable_of_indistinguishable h𝓕 hV (hBB.symm.trans hBV)
      fun ω ↦ (hBc ω).isRightContinuous
  have hM' : IsLocalMartingale 𝓕 P fun t ω ↦ A t ω - B t ω := by
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hB₀.isLocalMartingale ?_
    filter_upwards [hBB] with ω h1 t
    rw [h1 t]
  have hM'c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω - B t ω := hAc.mono fun ω h1 ↦ h1.fun_sub (hBc ω)
  have hM'' : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - (A t ω - B t ω) :=
    IsLocalMartingale.sub h𝓕 hM hM' (hcad.mono fun ω h1 ↦ h1.isRightContinuous)
      (hM'c.mono fun ω h1 ↦ h1.isRightContinuous)
  have hM''c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω - (A t ω - B t ω) := by
    filter_upwards [hcad, hM'c] with ω h1 h2 using h1.fun_sub h2
  have hj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ M s ω - (A s ω - B s ω)) t =
      pathJump (fun s ↦ M s ω) t - largePart c (pathJump (fun s ↦ M s ω) t) +
        pathJump (fun s ↦ B s ω) t := by
    filter_upwards [hcad, hAc, hM'c, hAj] with ω h1 h2 h3 h4 t
    rw [pathJump_sub_of_isCadlag h1 h3, pathJump_sub_of_isCadlag h2 (hBc ω), h4 t]
    ring
  have hup : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ B s ω) t ≤ c / 2 := by
    refine ae_forall_pathJump_le_of_isStronglyPredictable h𝓕 hB hBc hM'' hM''c (half_pos hc) ?_
    filter_upwards [hj] with ω h1 t
    rw [h1 t]
    linarith [(abs_le.1 (abs_sub_largePart_le hc (pathJump (fun s ↦ M s ω) t))).1]
  have hlow : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ -B s ω) t ≤ c / 2 := by
    refine ae_forall_pathJump_le_of_isStronglyPredictable h𝓕 (B := fun t ω ↦ -B t ω)
      (StronglyMeasurable.neg hB) (fun ω ↦ (hBc ω).fun_continuous_comp continuous_neg)
      (IsLocalMartingale.neg hM'') (hM''c.mono fun ω h1 ↦ h1.fun_continuous_comp continuous_neg)
      (half_pos hc) ?_
    filter_upwards [hj, hM''c] with ω h1 h2 t
    rw [pathJump_fun_neg_of_isCadlag h2, pathJump_fun_neg_of_isCadlag (hBc ω), h1 t]
    linarith [(abs_le.1 (abs_sub_largePart_le hc (pathJump (fun s ↦ M s ω) t))).2]
  refine ⟨B₀, hB₀, hAi, ?_⟩
  · have hb : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω - (A s ω - B s ω)) t| ≤ c := by
      filter_upwards [hj, hup, hlow] with ω h1 h2 h3 t
      have h4 := abs_le.1 (abs_sub_largePart_le hc (pathJump (fun s ↦ M s ω) t))
      have h5 := h3 t
      rw [pathJump_fun_neg_of_isCadlag (hBc ω)] at h5
      rw [h1 t, abs_le]
      constructor <;> linarith [h2 t]
    filter_upwards [hb, hBB] with ω h1 h2 t
    have heq : (fun r ↦ M r ω - (A r ω - B₀ r ω)) = fun r ↦ M r ω - (A r ω - B r ω) := by
      funext r
      rw [h2 r]
    rw [heq]
    exact h1 t

private lemma abs_sub_largePart_le_abs (c x : ℝ) : |x - largePart c x| ≤ |x| := by
  let q := min 1 (max 0 (4 * |x| / c - 1))
  have hq0 : 0 ≤ q := le_min zero_le_one (le_max_left _ _)
  have hq1 : q ≤ 1 := min_le_left _ _
  have heq : x - largePart c x = x * (1 - q) := by rw [largePart]; ring
  rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.2 hq1)]
  exact mul_le_of_le_one_right (abs_nonneg x) (by linarith)

private lemma largePart_eq_self {c x : ℝ} (hc : 0 < c) (hx : c ≤ 2 * |x|) : largePart c x = x := by
  have h2 : 1 ≤ 4 * |x| / c - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    nlinarith
  rw [largePart, min_eq_left (h2.trans (le_max_right _ _)), mul_one]

private lemma aemeasurable_tsum_sq_sub_largePart (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c : ℝ} (hc : 0 < c) :
    AEMeasurable (fun ω ↦ ∑' s : ℝ≥0,
      ‖pathJump (fun r ↦ M r ω) s - largePart c (pathJump (fun r ↦ M r ω) s)‖ₑ ^ 2) P := by
  have hfin := lintegral_tsum_sq_pathJump_le.2 hM
  let T : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0)) ^ 2
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑' s : Set.Iic t,
    pathJump (fun r ↦ M r ω) (s : ℝ≥0) * largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑' s : Set.Iic t,
    (largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))) ^ 2
  have hT : ∀ t, Measurable[𝓕 t] (T t) := fun t ↦
    (adapted_tsum_sq_pathJump h𝓕 hM.stronglyAdapted.adapted hcad hfin).1 t
  have hU : ∀ t, Measurable[𝓕 t] (U t) := by
    intro t
    have hg0 : ∀ᶠ x in 𝓝 (0 : ℝ), x * largePart c x = 0 := by
      filter_upwards [eventually_largePart_eq_zero hc] with x hx
      rw [hx, mul_zero]
    exact (adapted_tsum_comp_pathJump h𝓕 hM.stronglyAdapted.adapted hcad
      (continuous_id.mul (continuous_largePart c)) hg0).1 t
  have hV : ∀ t, Measurable[𝓕 t] (V t) := by
    intro t
    have hg0 : ∀ᶠ x in 𝓝 (0 : ℝ), (largePart c x) ^ 2 = 0 := by
      filter_upwards [eventually_largePart_eq_zero hc] with x hx
      rw [hx, zero_pow two_ne_zero]
    exact (adapted_tsum_comp_pathJump h𝓕 hM.stronglyAdapted.adapted hcad
      (by
        exact ((continuous_largePart c).mul (continuous_largePart c)).congr
          (fun x ↦ by simp only [Pi.mul_apply, pow_two]) :
        Continuous fun x : ℝ ↦ (largePart c x) ^ 2) hg0).1 t
  have hEq (ω : Ω) (t : ℝ≥0)
      (hfinω : ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞) :
      (∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0) -
        largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))) ^ 2) = T t ω - 2 * U t ω + V t ω := by
    have hs : Summable fun s : Set.Iic t ↦ (pathJump (fun r ↦ M r ω) (s : ℝ≥0)) ^ 2 := summable_sq_of_tsum_enorm_sq_ne_top hfinω.ne
    have hg : Summable fun s : Set.Iic t ↦
        (largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))) ^ 2 := by
      refine Summable.of_norm_bounded hs fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := abs_largePart_le c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))
      have h0 := abs_nonneg (pathJump (fun r ↦ M r ω) (s : ℝ≥0))
      have h1 := abs_nonneg (largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0)))
      simpa only [sq_abs] using (sq_le_sq₀ h1 h0).2 h
    have hfg : Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ M r ω) (s : ℝ≥0) *
        largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0)) := by
      refine Summable.of_norm_bounded hs fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, ← sq_abs]
      have h := abs_largePart_le c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))
      calc
        |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| *
            |largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))| ≤
            |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| *
              |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| ^ 2 := by ring
    exact tsum_sub_sq hs hg hfg
  let G : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ENNReal.ofReal (T (m : ℝ≥0) ω - 2 * U (m : ℝ≥0) ω + V (m : ℝ≥0) ω)
  have hGmeas : ∀ m, Measurable (G m) := by
    intro m
    exact Measurable.ennreal_ofReal (((((hT _).sub ((hU _).const_mul 2)).add (hV _)).mono
      (𝓕.le _) le_rfl))
  have hEqSup : (fun ω ↦ ∑' s : ℝ≥0,
      ‖pathJump (fun r ↦ M r ω) s - largePart c (pathJump (fun r ↦ M r ω) s)‖ₑ ^ 2) =ᵐ[P]
      fun ω ↦ ⨆ m, G m ω := by
    filter_upwards [hfin] with ω hω
    rw [tsum_eq_iSup_tsum_Iic_natCast]
    refine iSup_congr fun m ↦ ?_
    have hfinm := hω (m : ℝ≥0)
    have hs : Summable fun s : Set.Iic (m : ℝ≥0) ↦ (pathJump (fun r ↦ M r ω) (s : ℝ≥0)) ^ 2 := summable_sq_of_tsum_enorm_sq_ne_top hfinm.ne
    have hg : Summable fun s : Set.Iic (m : ℝ≥0) ↦
        (largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))) ^ 2 := by
      refine Summable.of_norm_bounded hs fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := abs_largePart_le c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))
      have h0 := abs_nonneg (pathJump (fun r ↦ M r ω) (s : ℝ≥0))
      have h1 := abs_nonneg (largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0)))
      simpa only [sq_abs] using (sq_le_sq₀ h1 h0).2 h
    have hfg : Summable fun s : Set.Iic (m : ℝ≥0) ↦ pathJump (fun r ↦ M r ω) (s : ℝ≥0) *
        largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0)) := by
      refine Summable.of_norm_bounded hs fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, ← sq_abs]
      have h := abs_largePart_le c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))
      calc
        |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| *
            |largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))| ≤
            |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| *
              |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = |pathJump (fun r ↦ M r ω) (s : ℝ≥0)| ^ 2 := by ring
    have hs' : Summable fun s : Set.Iic (m : ℝ≥0) ↦
        (pathJump (fun r ↦ M r ω) (s : ℝ≥0) - largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))) ^ 2 :=
      ((hs.sub (hfg.mul_left 2)).add hg).congr fun s ↦ by ring
    change (∑' s : Set.Iic (m : ℝ≥0),
      ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0) - largePart c (pathJump (fun r ↦ M r ω) (s : ℝ≥0))‖ₑ ^ 2) =
        ENNReal.ofReal (T (m : ℝ≥0) ω - 2 * U (m : ℝ≥0) ω + V (m : ℝ≥0) ω)
    rw [← hEq ω (m : ℝ≥0) hfinm]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun s ↦ sq_nonneg _) hs']
    refine tsum_congr fun s ↦ ?_
    rw [enorm_sq_eq_ofReal_sq]
  exact (aemeasurable_congr hEqSup).2 (Measurable.iSup hGmeas).aemeasurable

private lemma exists_largePart_energy_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hEnergy : ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s‖ₑ ^ 2 ∂P < ∞) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / ((N : ℝ) + 1) ∧ (∫⁻ ω, ∑' s : ℝ≥0,
      ‖pathJump (fun r ↦ M r ω) s - largePart c (pathJump (fun r ↦ M r ω) s)‖ₑ ^ 2 ∂P) ≤
        (1 / ((N : ℝ≥0∞) + 1)) := by
  have hfin := lintegral_tsum_sq_pathJump_le.2 hM
  have hmeasTotal := aemeasurable_tsum_sq_pathJump_of_finite h𝓕 hM.stronglyAdapted.adapted hcad hfin
  have hglobal : ∀ᵐ ω ∂P, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s‖ₑ ^ 2 < ∞ :=
    ae_lt_top' hmeasTotal hEnergy.ne
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let E : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∑' s : ℝ≥0,
    ‖pathJump (fun r ↦ M r ω) s - largePart (c n) (pathJump (fun r ↦ M r ω) s)‖ₑ ^ 2
  have hc (n : ℕ) : 0 < c n := by positivity
  have hmeas (n : ℕ) : AEMeasurable (E n) P := aemeasurable_tsum_sq_sub_largePart h𝓕 hM hcad (hc n)
  have hbound (n : ℕ) : E n ≤ᵐ[P] fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s‖ₑ ^ 2 := by
    refine .of_forall fun ω ↦ ENNReal.tsum_le_tsum fun s ↦ ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      have h := abs_sub_largePart_le_abs (c n) (pathJump (fun r ↦ M r ω) s)
      have h0 := abs_nonneg (pathJump (fun r ↦ M r ω) s)
      have h1 := abs_nonneg (pathJump (fun r ↦ M r ω) s - largePart (c n) (pathJump (fun r ↦ M r ω) s))
      nlinarith)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ E n ω) atTop (𝓝 0) := by
    filter_upwards [hglobal] with ω hω
    have hs : Summable fun s : ℝ≥0 ↦ (pathJump (fun r ↦ M r ω) s) ^ 2 := summable_sq_of_tsum_enorm_sq_ne_top hω.ne
    have hpoint (s : ℝ≥0) : Tendsto (fun n ↦
        (pathJump (fun r ↦ M r ω) s - largePart (c n) (pathJump (fun r ↦ M r ω) s)) ^ 2) atTop (𝓝 0) := by
      by_cases hx : pathJump (fun r ↦ M r ω) s = 0
      · simp [hx, largePart]
      · have hpos : 0 < |pathJump (fun r ↦ M r ω) s| := abs_pos.2 hx
        have hct : Tendsto c atTop (𝓝 0) := by
          simpa [c] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hev : ∀ᶠ n in atTop, c n ≤ 2 * |pathJump (fun r ↦ M r ω) s| := by
          have hlt : (0 : ℝ) < 2 * |pathJump (fun r ↦ M r ω) s| := by positivity
          exact (hct.eventually (Iio_mem_nhds hlt)).mono fun n hn ↦ hn.le
        refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
        change 0 = (pathJump (fun r ↦ M r ω) s - largePart (c n) (pathJump (fun r ↦ M r ω) s)) ^ 2
        rw [largePart_eq_self (hc n) hn, sub_self, zero_pow two_ne_zero]
    have hs' : Tendsto (fun n ↦ ∑' s : ℝ≥0,
        (pathJump (fun r ↦ M r ω) s - largePart (c n) (pathJump (fun r ↦ M r ω) s)) ^ 2) atTop (𝓝 0) := by
      have h := tendsto_tsum_of_dominated_convergence
        (f := fun n (s : ℝ≥0) ↦
          (pathJump (fun r ↦ M r ω) s - largePart (c n) (pathJump (fun r ↦ M r ω) s)) ^ 2)
        (g := fun _ : ℝ≥0 ↦ (0 : ℝ)) (bound := fun s ↦ (pathJump (fun r ↦ M r ω) s) ^ 2)
        hs (fun s ↦ by simpa using hpoint s) (.of_forall fun n s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq.2 (abs_sub_largePart_le_abs _ _))
      simpa using h
    have hOf := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hs'
    simp only [Function.comp_def, ENNReal.ofReal_zero] at hOf
    refine hOf.congr' (.of_forall fun n ↦ ?_)
    have hsumm : Summable fun s : ℝ≥0 ↦
        (pathJump (fun r ↦ M r ω) s - largePart (c n) (pathJump (fun r ↦ M r ω) s)) ^ 2 := by
      exact Summable.of_norm_bounded hs fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.2 (abs_sub_largePart_le_abs _ _)
    exact (tsum_enorm_sq_eq_ofReal_tsum hsumm).symm
  have htend : Tendsto (fun n ↦ ∫⁻ ω, E n ω ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence'
      (fun ω ↦ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s‖ₑ ^ 2) hmeas hbound hEnergy.ne hlim
    simpa using h
  have hpos : (0 : ℝ≥0∞) < 1 / ((N : ℝ≥0∞) + 1) := by
    rw [one_div]
    exact ENNReal.inv_pos.2 (by finiteness)
  obtain ⟨n, hn, hNn⟩ := ((htend.eventually (Iio_mem_nhds hpos)).and (eventually_ge_atTop N)).exists
  exact ⟨c n, hc n, one_div_le_one_div_of_le (by positivity) (by gcongr), hn.le⟩

private lemma isL2BoundedMartingale_and_totalSup_sq_le_of_compensator
    (h𝓕 : 𝓕.IsCompleteFor P) {B A : ℝ≥0 → Ω → ℝ} (hBad : Adapted 𝓕 B)
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hBliv : HasLocallyIntegrableVariation 𝓕 P B)
    (hA : IsSignedCompensator 𝓕 P B A) {c : ℝ≥0∞} (hc : c < ∞)
    (hbound : (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ B r ω) s‖ₑ ^ 2 ∂P) ≤ c) :
    IsL2BoundedMartingale 𝓕 P (fun t ω ↦ B t ω - A t ω) ∧
      (∫⁻ ω, (totalSup (fun t ω ↦ B t ω - A t ω) ω) ^ 2 ∂P) ≤ 4 * c := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - A t ω
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑' s : Set.Iic t, (pathJump (fun r ↦ D r ω) (s : ℝ≥0)) ^ 2
  have hBcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω := hA.isCadlag
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := hA.isCadlag_compensator
  have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω := by
    filter_upwards [hBcad, hAcad] with ω h1 h2 using h1.fun_sub h2
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hB0, hA.zero] with ω h1 h2
    simp [D, h1, h2]
  have hDlm : IsLocalMartingale 𝓕 P D := hA.isLocalMartingale
  have hDsem : IsSemimartingale 𝓕 P D :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 D hDlm hDcad
  have hAad : Adapted 𝓕 A := adapted_of_isPredictableProcess h𝓕 hA.isPredictableProcess
  have hDad : Adapted 𝓕 D := fun t ↦ (hBad t).sub (hAad t)
  have hDfv : HasLocallyFiniteVariation P D := hasLocallyFiniteVariation_sub
    hBliv.hasLocallyFiniteVariation hA.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hfinPath := ae_tsum_sq_pathJump_lt_top hDfv hDcad
  obtain ⟨hQad, hQmono, hQrc, hQjump⟩ := adapted_tsum_sq_pathJump h𝓕 hDad hDcad hfinPath
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hDsem hDsem).1
  have hCsum := ae_optionalCovariation_eq_tsum h𝓕 hDfv hC
  have hCQ : Indistinguishable P C Q := by
    filter_upwards [hCsum] with ω h t
    simpa only [Q, pow_two] using (h t).2
  have hQcov : IsOptionalCovariation 𝓕 P D D Q :=
    IsOptionalCovariation.congr h𝓕 hC (.refl P D) (.refl P D) hCQ
  have hD_energy : (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2 ∂P) ≤ c :=
    (lintegral_tsum_sq_pathJump_sub_compensator_le h𝓕 hBad hBliv hA).trans hbound
  have hQsup : ∀ᵐ ω ∂P, (⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω)) =
      ∑' s : ℝ≥0, ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2 := by
    filter_upwards [hQmono, hDcad, hDfv] with ω hmono hcad hfv
    apply le_antisymm
    · refine iSup_le fun t ↦ ?_
      calc
        ENNReal.ofReal (Q t ω) ≤ ENNReal.ofReal (Q (Nat.ceil t : ℝ≥0) ω) :=
          ENNReal.ofReal_le_ofReal (hmono (Nat.le_ceil t))
        _ = ∑' s : Set.Iic (Nat.ceil t : ℝ≥0),
            ‖pathJump (fun r ↦ D r ω) (s : ℝ≥0)‖ₑ ^ 2 := by
          have hsumm_abs := summable_abs_pathJump hfv hcad.isRightContinuous (Nat.ceil t : ℝ≥0)
          have hsumm_sq := summable_sq_of_summable_abs hsumm_abs
          rw [tsum_enorm_sq_eq_ofReal_tsum hsumm_sq]
        _ ≤ ∑' s : ℝ≥0, ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2 := by
          rw [tsum_subtype (Set.Iic (Nat.ceil t : ℝ≥0))
            (fun s ↦ ‖pathJump (fun r ↦ D r ω) s‖ₑ ^ 2)]
          refine ENNReal.tsum_le_tsum fun s ↦ ?_
          by_cases hs : s ∈ Set.Iic (Nat.ceil t : ℝ≥0) <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs]
    · rw [tsum_eq_iSup_tsum_Iic_natCast]
      refine iSup_le fun m ↦ ?_
      calc
        (∑' s : Set.Iic (m : ℝ≥0), ‖pathJump (fun r ↦ D r ω) (s : ℝ≥0)‖ₑ ^ 2) =
            ENNReal.ofReal (Q (m : ℝ≥0) ω) := by
          have hsumm_abs := summable_abs_pathJump hfv hcad.isRightContinuous (m : ℝ≥0)
          have hsumm_sq := summable_sq_of_summable_abs hsumm_abs
          rw [tsum_enorm_sq_eq_ofReal_tsum hsumm_sq]
        _ ≤ ⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω) := le_iSup (fun t ↦ ENNReal.ofReal (Q t ω)) _
  have hQint : ∫⁻ ω, (⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω)) ∂P < ∞ := by
    rw [lintegral_congr_ae hQsup]
    exact lt_of_le_of_lt hD_energy hc
  obtain ⟨hL2, hDbound⟩ :=
    isL2BoundedMartingale_and_lintegral_totalSup_sq_le_four_mul_optionalCovariation
      h𝓕 hDlm hD0 hDcad hQcov hQint
  refine ⟨hL2, hDbound.trans ?_⟩
  rw [lintegral_congr_ae hQsup]
  gcongr

end CompensatedJumpInequality

section SquareLimit

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- A martingale bounded in `L²` has a limit at infinity. -/
private lemma exists_ae_tendsto_of_isL2BoundedMartingale {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) :
    ∃ ξ : Ω → ℝ, AEStronglyMeasurable ξ P ∧ ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (ξ ω)) := by
  have h1 : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun t ↦ M t ω) atTop (𝓝 l) := by
    refine Kallenberg.Internal.Martingale.submartingale_ae_exists_tendsto_atTop hM.martingale.submartingale
      (hM.isCadlag.mono fun ω h ↦ h.isRightContinuous) (C := (⨆ t, eLpNorm (M t) 2 P).toNNReal) fun t ↦ ?_
    rw [ENNReal.coe_toNNReal hM.bounded.ne]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (le_iSup (fun t ↦ eLpNorm (M t) 2 P) t)
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun t ↦ M t ω) atTop (𝓝 (limUnder atTop fun t ↦ M t ω)) :=
    h1.mono fun ω h ↦ tendsto_nhds_limUnder h
  refine ⟨_, ?_, h2⟩
  exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := fun n : ℕ ↦ M n)
    (fun n ↦ ((hM.martingale.stronglyAdapted n).mono (𝓕.le n)).aestronglyMeasurable)
    (h2.mono fun ω h ↦ h.comp tendsto_natCast_atTop_atTop)

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_totalSup_sub {M N : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted 𝓕 M) (hN : StronglyAdapted 𝓕 N)
    (hMc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hNc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω) :
    AEMeasurable (fun ω ↦ totalSup (fun t ω ↦ M t ω - N t ω) ω) P := by
  refine aemeasurable_totalSup _ (fun t ↦ (((hM t).sub (hN t)).mono (𝓕.le t)).measurable.aemeasurable) ?_
  filter_upwards [hMc, hNc] with ω h1 h2 using (h1.fun_sub h2).isRightContinuous

/-- A sequence of martingales bounded in `L²`, which is a Cauchy sequence for the mean of the
squared maximum, converges in the same sense. -/
private lemma exists_isL2BoundedMartingale_tendsto [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {D : ℕ → ℝ≥0 → Ω → ℝ}
    (hD : ∀ n, IsL2BoundedMartingale 𝓕 P (D n)) {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ i j, ∫⁻ ω, totalSup (fun t ω ↦ D i t ω - D j t ω) ω ^ 2 ∂P ≤ r i + r j) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsL2BoundedMartingale 𝓕 P N ∧
      Tendsto (fun n ↦ ∫⁻ ω, totalSup (fun t ω ↦ D n t ω - N t ω) ω ^ 2 ∂P) atTop (𝓝 0) := by
  have hmeas {M N : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedMartingale 𝓕 P M) (hN : IsL2BoundedMartingale 𝓕 P N) :=
    aemeasurable_totalSup_sub hM.martingale.stronglyAdapted hN.martingale.stronglyAdapted hM.isCadlag hN.isCadlag
  choose ξ hξm hξ using fun n ↦ exists_ae_tendsto_of_isL2BoundedMartingale (hD n)
  obtain ⟨N, -, hN, -, -, -, hlim⟩ := exists_isL2BoundedMartingale_of_cauchy h𝓕 hD hξ fun ε hε ↦ by
    have hε2 : 0 < ε ^ 2 / 2 := ENNReal.half_pos (ENNReal.pow_pos hε 2).ne'
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hε2))
    refine ⟨K, fun i hi j hj ↦ ?_⟩
    have h1 : eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P ≤ eLpNorm (fun ω ↦ totalSup (fun t ω ↦ D i t ω - D j t ω) ω) 2 P := by
      refine eLpNorm_mono_enorm_ae ((hξm i).sub (hξm j)) ?_
      filter_upwards [hξ i, hξ j] with ω h2 h3
      exact le_of_tendsto' (h2.sub h3).enorm fun t ↦ le_iSup (fun t ↦ ‖D i t ω - D j t ω‖ₑ) t
    refine lt_of_pow_lt_pow_left' 2 ?_
    calc eLpNorm (fun ω ↦ ξ i ω - ξ j ω) 2 P ^ 2 ≤ _ := pow_le_pow_left' h1 2
      _ = _ := eLpNorm_two_sq_of_ennreal (hmeas (hD i) (hD j))
      _ ≤ r i + r j := h i j
      _ < ε ^ 2 / 2 + ε ^ 2 / 2 := ENNReal.add_lt_add (hK i hi) (hK j hj)
      _ = ε ^ 2 := ENNReal.add_halves _
  refine ⟨N, hN, ?_⟩
  have h1 := ((ENNReal.continuous_pow 2).tendsto 0).comp hlim
  rw [zero_pow two_ne_zero] at h1
  exact h1.congr fun n ↦ eLpNorm_two_sq_of_ennreal (hmeas (hD n) hN)

end SquareLimit

section Existence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The mean of the sum of the squared jumps of a martingale bounded in `L²` is finite. -/
private lemma lintegral_tsum_sq_pathJump_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) :
    ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s‖ₑ ^ 2 ∂P < ∞ := by
  have hfin := lintegral_tsum_sq_pathJump_le.2 (isLocalL2Martingale_of_isL2BoundedMartingale hM)
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ ∑' s : Set.Iic (n : ℝ≥0), ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2) P := by
    have h1 := (((adapted_tsum_sq_pathJump h𝓕 hM.martingale.stronglyAdapted.adapted hM.isCadlag hfin).1 (n : ℝ≥0)).mono
      (𝓕.le _) le_rfl).ennreal_ofReal
    refine h1.aemeasurable.congr ?_
    filter_upwards [hfin] with ω h2
    have h3 : Summable fun s : Set.Iic (n : ℝ≥0) ↦ pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
      refine (ENNReal.summable_toReal (h2 n).ne).congr fun s ↦ ?_
      rw [enorm_sq_eq_ofReal_sq, ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun s ↦ sq_nonneg _) h3]
    simp only [enorm_sq_eq_ofReal_sq]
  have hmono (ω : Ω) : Monotone fun n : ℕ ↦ ∑' s : Set.Iic (n : ℝ≥0), ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 :=
    fun i j hij ↦ ENNReal.tsum_mono_subtype (fun s ↦ ‖pathJump (fun r ↦ M r ω) s‖ₑ ^ 2)
      (Set.Iic_subset_Iic.2 (Nat.cast_le.2 hij))
  calc ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s‖ₑ ^ 2 ∂P
      = ⨆ n : ℕ, ∫⁻ ω, ∑' s : Set.Iic (n : ℝ≥0), ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 ∂P := by
        rw [← lintegral_iSup' hmeas (.of_forall hmono)]
        exact lintegral_congr fun ω ↦ tsum_eq_iSup_tsum_Iic_natCast _
    _ ≤ (⨆ t, eLpNorm (M t) 2 P) ^ 2 := by
        refine iSup_le fun n ↦ (lintegral_tsum_sq_pathJump_le.1 hM n).trans ?_
        have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (p := 2) two_ne_zero
          ((hM.martingale.stronglyAdapted (n : ℝ≥0)).mono (𝓕.le _)).aestronglyMeasurable
        have h2 : ∫⁻ ω, ‖M n ω‖ₑ ^ 2 ∂P = eLpNorm (M n) 2 P ^ 2 := by simpa using h1.symm
        rw [h2]
        exact pow_le_pow_left' (le_iSup (fun t ↦ eLpNorm (M t) 2 P) _) 2
    _ < ∞ := ENNReal.pow_lt_top hM.bounded

private lemma abs_pathJump_le_two_mul {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (h : ∀ s, |x s| ≤ ε) (t : ℝ≥0) :
    |pathJump x t| ≤ 2 * ε := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · rw [Kallenberg.Internal.Compensator.pathJump_zero, abs_zero]
    linarith [(abs_nonneg _).trans (h 0)]
  · have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have h1 : |Function.leftLim x t| ≤ ε := le_of_tendsto' (hx.tendsto_nhdsLT_leftLim t).abs h
    rw [pathJump]
    linarith [abs_sub (x t) (Function.leftLim x t), h t]

omit [IsProbabilityMeasure P] in
/-- If the jumps of `M - D n` are at most `c n → 0` and `D n → D` for the mean of the squared
maximum, then `M - D` is continuous. -/
private lemma ae_continuous_sub_of_abs_pathJump_le {M D : ℝ≥0 → Ω → ℝ} {Dn : ℕ → ℝ≥0 → Ω → ℝ}
    (hMc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hDc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω)
    (hDnc : ∀ n, ∀ᵐ ω ∂P, IsCadlag fun t ↦ Dn n t ω) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ t, |pathJump (fun r ↦ M r ω - Dn n r ω) t| ≤ c n)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ totalSup (fun t ω ↦ Dn n t ω - D t ω) ω) P)
    (hlim : Tendsto (fun n ↦ ∫⁻ ω, totalSup (fun t ω ↦ Dn n t ω - D t ω) ω ^ 2 ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω - D t ω := by
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ totalSup (fun t ω ↦ Dn n t ω - D t ω) ω ^ 2) P := (hmeas n).pow_const 2
  have h1 : ∫⁻ ω, liminf (fun n ↦ totalSup (fun t ω ↦ Dn n t ω - D t ω) ω ^ 2) atTop ∂P = 0 :=
    le_antisymm ((lintegral_liminf_le' hm).trans_eq hlim.liminf_eq) zero_le
  have h2 := (lintegral_eq_zero_iff' (AEMeasurable.liminf hm)).1 h1
  filter_upwards [h2, hMc, hDc, ae_all_iff.2 hDnc, ae_all_iff.2 hj] with ω h3 h4 h5 h6 h7
  refine continuous_of_isCadlag_of_pathJump_eq_zero (h4.fun_sub h5) fun t ↦ ?_
  have h8 (ε : ℝ) (hε : 0 < ε) : |pathJump (fun r ↦ M r ω - D r ω) t| ≤ 3 * ε := by
    have h9 : liminf (fun n ↦ totalSup (fun t ω ↦ Dn n t ω - D t ω) ω ^ 2) atTop < ENNReal.ofReal ε ^ 2 := by
      rw [h3]
      exact ENNReal.pow_pos (ENNReal.ofReal_pos.2 hε) 2
    obtain ⟨n, hn, hcn⟩ := ((frequently_lt_of_liminf_lt (by isBoundedDefault) h9).and_eventually
      (hc.eventually (gt_mem_nhds hε))).exists
    have h10 (s : ℝ≥0) : |Dn n s ω - D s ω| ≤ ε := by
      have h11 : ‖Dn n s ω - D s ω‖ₑ < ENNReal.ofReal ε :=
        (le_iSup (fun s ↦ ‖Dn n s ω - D s ω‖ₑ) s).trans_lt (lt_of_pow_lt_pow_left' 2 hn)
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hε] at h11
      exact h11.le
    have h12 : pathJump (fun r ↦ M r ω - D r ω) t =
        pathJump (fun r ↦ M r ω - Dn n r ω) t + pathJump (fun r ↦ Dn n r ω - D r ω) t := by
      rw [← pathJump_add_of_isCadlag (h4.fun_sub (h6 n)) ((h6 n).fun_sub h5)]
      congr 1
      funext r
      ring
    rw [h12]
    linarith [abs_add_le (pathJump (fun r ↦ M r ω - Dn n r ω) t) (pathJump (fun r ↦ Dn n r ω - D r ω) t), h7 n t,
      abs_pathJump_le_two_mul ((h6 n).fun_sub h5) h10 t]
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _))
  linarith [h8 (δ / 3) (by positivity)]

/-- The energy of the difference of two sums of large jumps. -/
private lemma lintegral_tsum_sq_pathJump_largeJumps_sub_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hMl : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ largeJumps c M r ω - largeJumps d M r ω) s‖ₑ ^ 2 ∂P ≤
      2 * (∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s - largePart c (pathJump (fun r ↦ M r ω) s)‖ₑ ^ 2 ∂P) +
        2 * ∫⁻ ω, ∑' s : ℝ≥0, ‖pathJump (fun r ↦ M r ω) s - largePart d (pathJump (fun r ↦ M r ω) s)‖ₑ ^ 2 ∂P := by
  obtain ⟨-, h1, -, h2⟩ := largeJumps_spec h𝓕 hMl hcad hc
  obtain ⟨-, h3, -, h4⟩ := largeJumps_spec h𝓕 hMl hcad hd
  rw [← lintegral_const_mul' _ _ (by finiteness), ← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_add_left' ((aemeasurable_tsum_sq_sub_largePart h𝓕 hM hcad hc).const_mul _)]
  refine lintegral_mono_ae ?_
  filter_upwards [h1, h2, h3, h4] with ω h1 h2 h3 h4
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun s ↦ ?_
  rw [pathJump_sub_of_isCadlag h1 h3, h2, h4]
  exact (enorm_sub_sq_le _ _ (pathJump (fun r ↦ M r ω) s)).trans_eq
    (by rw [enorm_sub_rev (largePart c _), enorm_sub_rev (largePart d _)])

/-- The difference of two sums of large jumps has locally integrable variation. -/
private lemma hasLocallyIntegrableVariation_largeJumps_sub (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hMl : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    HasLocallyIntegrableVariation 𝓕 P fun t ω ↦ largeJumps c M t ω - largeJumps d M t ω := by
  obtain ⟨h1, h2, h3, h4⟩ := largeJumps_spec h𝓕 hMl hcad hc
  obtain ⟨k1, k2, k3, k4⟩ := largeJumps_spec h𝓕 hMl hcad hd
  refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 (fun t ↦ (h1 t).sub (k1 t)) ?_
    (hasLocallyFiniteVariation_sub h3 k3) hMl hcad (isLocalizingSequence_const_top 𝓕 P) (C := fun _ ↦ 2) ?_
  · filter_upwards [h2, k2] with ω h k using h.fun_sub k
  · filter_upwards [h2, h4, k2, k4] with ω h2 h4 k2 k4 _ t _ _
    rw [pathJump_sub_of_isCadlag h2 k2, h4, k4]
    linarith [abs_sub (largePart c (pathJump (fun s ↦ M s ω) t)) (largePart d (pathJump (fun s ↦ M s ω) t)),
      abs_largePart_le c (pathJump (fun s ↦ M s ω) t), abs_largePart_le d (pathJump (fun s ↦ M s ω) t)]

/-- Step for [kallenberg2021], Theorem 20.14 (i), for a martingale bounded in `L²`: it is the sum of
a continuous process and of a limit of martingales of locally finite variation. -/
private lemma exists_limit_of_isL2BoundedMartingale (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedMartingale 𝓕 P M) :
    ∃ (D : ℝ≥0 → Ω → ℝ) (N : ℕ → ℝ≥0 → Ω → ℝ), IsL2BoundedMartingale 𝓕 P D ∧ (∀ n, IsL2BoundedMartingale 𝓕 P (N n)) ∧
      (∀ n, HasLocallyFiniteVariation P (N n)) ∧
        Tendsto (fun n ↦ ∫⁻ ω, totalSup (fun t ω ↦ N n t ω - D t ω) ω ^ 2 ∂P) atTop (𝓝 0) ∧
          ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω - D t ω := by
  have hE := lintegral_tsum_sq_pathJump_lt_top h𝓕 hM
  have hM2 := isLocalL2Martingale_of_isL2BoundedMartingale hM
  have hMl : IsLocalMartingale 𝓕 P M := isLocalMartingale_of_martingale hM.martingale
  choose c hc hc1 hcE using exists_largePart_energy_le h𝓕 hM2 hM.isCadlag hE
  choose B hB hAi hj using fun n ↦ exists_compensated_largePart h𝓕 hMl hM.isCadlag (hc n)
  have hspec (n : ℕ) := largeJumps_spec h𝓕 hMl hM.isCadlag (hc n)
  have hD (n : ℕ) : IsL2BoundedMartingale 𝓕 P fun t ω ↦ largeJumps (c n) M t ω - B n t ω := by
    refine (isL2BoundedMartingale_and_totalSup_sq_le_of_compensator h𝓕 (hspec n).1 (.of_forall (largeJumps_zero (c n) M))
      (hAi n) (hB n) hE (lintegral_mono_ae ?_)).1
    filter_upwards [(hspec n).2.2.2] with ω h1
    refine ENNReal.tsum_le_tsum fun s ↦ ?_
    rw [h1 s, enorm_sq_eq_ofReal_sq, enorm_sq_eq_ofReal_sq]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq.2 (abs_largePart_le _ _))
  let r : ℕ → ℝ≥0∞ := fun n ↦ 8 * (1 / ((n : ℝ≥0∞) + 1))
  have hr : Tendsto r atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
      have h2 := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using h2
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 8) h1 (.inr (by finiteness))
  have hDD (i j : ℕ) : ∫⁻ ω, totalSup (fun t ω ↦ (largeJumps (c i) M t ω - B i t ω) - (largeJumps (c j) M t ω - B j t ω)) ω ^ 2 ∂P ≤
      r i + r j := by
    have h1 : IsSignedCompensator 𝓕 P (fun t ω ↦ largeJumps (c i) M t ω - largeJumps (c j) M t ω) fun t ω ↦ B i t ω - B j t ω := by
      simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using isSignedCompensator_linear h𝓕 (hB i) (hB j) 1 (-1)
    have h2 : Adapted 𝓕 fun t ω ↦ largeJumps (c i) M t ω - largeJumps (c j) M t ω := fun t ↦ ((hspec i).1 t).sub ((hspec j).1 t)
    have h3 := (isL2BoundedMartingale_and_totalSup_sq_le_of_compensator h𝓕 h2 (.of_forall fun ω ↦ by simp only [largeJumps_zero, sub_self])
      (hasLocallyIntegrableVariation_largeJumps_sub h𝓕 hMl hM.isCadlag (hc i) (hc j)) h1
      (c := 2 * (1 / ((i : ℝ≥0∞) + 1)) + 2 * (1 / ((j : ℝ≥0∞) + 1))) (by finiteness)
      ((lintegral_tsum_sq_pathJump_largeJumps_sub_le h𝓕 hM2 hMl hM.isCadlag (hc i) (hc j)).trans
        (add_le_add (mul_le_mul_right (hcE i) 2) (mul_le_mul_right (hcE j) 2)))).2
    refine le_of_eq_of_le ?_ (h3.trans_eq ?_)
    · refine lintegral_congr fun ω ↦ ?_
      congr 2
      funext t ω
      ring
    · simp only [r]
      rw [mul_add, ← mul_assoc, ← mul_assoc]
      norm_num
  obtain ⟨D, hDL, hlim⟩ := exists_isL2BoundedMartingale_tendsto h𝓕 hD hr hDD
  refine ⟨D, fun n t ω ↦ largeJumps (c n) M t ω - B n t ω, hDL, hD, fun n ↦ hasLocallyFiniteVariation_sub (hspec n).2.2.1
    (hB n).hasLocallyIntegrableVariation.hasLocallyFiniteVariation, hlim, ?_⟩
  have hc0 : Tendsto c atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hc n).le) hc1 tendsto_one_div_add_atTop_nhds_zero_nat
  exact ae_continuous_sub_of_abs_pathJump_le hM.isCadlag hDL.isCadlag (fun n ↦ (hD n).isCadlag) hc0 hj
    (fun n ↦ aemeasurable_totalSup_sub (hD n).martingale.stronglyAdapted hDL.martingale.stronglyAdapted (hD n).isCadlag hDL.isCadlag) hlim

/-- Step for [kallenberg2021], Theorem 20.14 (i), for a local `L²`-martingale: the limits on the
successive localizing intervals are glued. -/
private lemma exists_limit_of_isLocalL2Martingale (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M) :
    ∃ (D : ℝ≥0 → Ω → ℝ) (N : ℕ → ℝ≥0 → Ω → ℝ), IsLocalMartingale 𝓕 P D ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ n, IsLocalMartingale 𝓕 P (N n) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ N n t ω) ∧ HasLocallyFiniteVariation P (N n)) ∧
        (∀ n : ℕ, ∫⁻ ω, totalSup (fun t ω ↦ D t ω - N n t ω) ω ^ 2 ∂P ≤ ((n : ℝ≥0∞) + 1)⁻¹) ∧
          ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω - D t ω := by
  obtain ⟨τ, hτ, hτM⟩ := hM.exists_localizing
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ Nat.casesOn k (fun _ ↦ 0) τ
  have hρ : IsLocalizingSequence 𝓕 ρ P :=
    { isStoppingTime := fun k ↦ by
        cases k with
        | zero => exact isStoppingTime_const 𝓕 0
        | succ k => exact hτ.isStoppingTime k
      tendsto_top := hτ.tendsto_top.mono fun ω h ↦ (tendsto_add_atTop_iff_nat 1).1 h
      mono := hτ.mono.mono fun ω h ↦ monotone_nat_of_le_succ fun k ↦ by
        cases k with
        | zero => exact zero_le
        | succ k => exact h k.le_succ }
  choose D N hD hN hNv hlim hcont using fun k ↦ exists_limit_of_isL2BoundedMartingale h𝓕 (hτM k)
  have hm (k n : ℕ) : AEMeasurable (fun ω ↦ totalSup (fun t ω ↦ D k t ω - N k n t ω) ω) P :=
    aemeasurable_totalSup_sub (hD k).martingale.stronglyAdapted (hN k n).martingale.stronglyAdapted (hD k).isCadlag (hN k n).isCadlag
  have hex (n k : ℕ) : ∃ i, ∫⁻ ω, totalSup (fun t ω ↦ D k t ω - N k i t ω) ω ^ 2 ∂P ≤
      (4 ^ (k + 2))⁻¹ * (2⁻¹ ^ (k + 1) * ((n : ℝ≥0∞) + 1)⁻¹) := by
    have h1 : (0 : ℝ≥0∞) < (4 ^ (k + 2))⁻¹ * (2⁻¹ ^ (k + 1) * ((n : ℝ≥0∞) + 1)⁻¹) := by
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (by finiteness)) (ENNReal.mul_pos ?_ (ENNReal.inv_ne_zero.2 (by finiteness))).ne'
      exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 (by finiteness))
    obtain ⟨i, hi⟩ := ((hlim k).eventually (gt_mem_nhds h1)).exists
    refine ⟨i, le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) hi.le⟩
    congr 1
    exact iSup_congr fun t ↦ enorm_sub_rev _ _
  choose i hi using hex
  have hl {Z : ℝ≥0 → Ω → ℝ} (hZ : IsL2BoundedMartingale 𝓕 P Z) : IsLocalMartingale 𝓕 P Z := isLocalMartingale_of_martingale hZ.martingale
  refine ⟨gluedProcess ρ D, fun n ↦ gluedProcess ρ fun k ↦ N k (i n k), isLocalMartingale_gluedProcess h𝓕 hρ (fun k ↦ hl (hD k)) fun k ↦ (hD k).isCadlag,
    ae_isCadlag_gluedProcess hρ fun k ↦ (hD k).isCadlag, fun ω ↦ by simp [gluedProcess, stoppedProcess_zero_time], fun n ↦ ⟨?_, ?_, ?_⟩, fun n ↦ ?_, ?_⟩
  · exact isLocalMartingale_gluedProcess h𝓕 hρ (fun k ↦ hl (hN k _)) fun k ↦ (hN k _).isCadlag
  · exact ae_isCadlag_gluedProcess hρ fun k ↦ (hN k _).isCadlag
  · exact hasLocallyFiniteVariation_gluedProcess hρ fun k ↦ hNv k _
  · exact lintegral_totalSup_gluedProcess_sub_le hρ (fun k ↦ hm k _) (hi n)
  · filter_upwards [hρ.mono, hρ.tendsto_top, ae_all_iff.2 hcont] with ω h1 h2 h3
    have h4 := (continuous_gluedProcess (Z := fun k t ω ↦ stoppedProcess M (ρ (k + 1)) t ω - D k t ω) h1 h2 h3).add
      (continuous_const (y := M 0 ω))
    refine h4.congr fun t ↦ ?_
    have h5 := gluedProcess_stoppedProcess h1 h2 rfl M t
    have h6 := gluedProcess_sub (Z := fun k ↦ stoppedProcess M (ρ (k + 1))) (Z' := D) h1 h2 t
    change gluedProcess ρ (fun k t ω ↦ stoppedProcess M (ρ (k + 1)) t ω - D k t ω) t ω + M 0 ω = M t ω - gluedProcess ρ D t ω
    linarith

/-- Step for [kallenberg2021], Theorem 20.14 (i), existence: a semi-martingale `X` is
`X_0 + Xc + Xd` with a continuous local martingale `Xc` and a purely discontinuous semi-martingale
`Xd`. -/
private lemma exists_continuous_add_purelyDiscontinuous (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    ∃ Xc Xd : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P Xc ∧ (∀ᵐ ω ∂P, Xc 0 ω = 0) ∧
      IsPurelyDiscontinuousSemimartingale 𝓕 P Xd ∧ Indistinguishable P X fun t ω ↦ X 0 ω + Xc t ω + Xd t ω := by
  obtain ⟨M, A, hdec, hL⟩ := exists_isSemimartingaleDecomposition_isLocalL2Martingale h𝓕 hX
  obtain ⟨⟨hLl, hLc, -⟩, -⟩ := isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hL hL
  obtain ⟨D, N, hD, hDc, hD0, hN, hlim, hcont⟩ := exists_limit_of_isLocalL2Martingale h𝓕 hL
  have hXd : IsSemimartingaleDecomposition 𝓕 P (fun t ω ↦ D t ω + A t ω) D A :=
    { adapted := fun t ↦ (hD.stronglyAdapted t).measurable.add (hdec.adapted_variation t)
      isLocalMartingale := hD
      isCadlag_martingale := hDc
      adapted_variation := hdec.adapted_variation
      isCadlag_variation := hdec.isCadlag_variation
      zero_variation := hdec.zero_variation
      hasLocallyFiniteVariation := hdec.hasLocallyFiniteVariation
      indistinguishable := .refl P _ }
  refine ⟨fun t ω ↦ M t ω - M 0 ω - D t ω, fun t ω ↦ D t ω + A t ω, ⟨IsLocalMartingale.sub h𝓕 hLl hD
    (hLc.mono fun ω h ↦ h.isRightContinuous) (hDc.mono fun ω h ↦ h.isRightContinuous), hcont⟩, .of_forall fun ω ↦ by simp [hD0],
    ⟨D, A, hXd, N, hN, fun t _ ↦ ?_⟩, ?_⟩
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simp only [Nat.cast_add, Nat.cast_one] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦
      (lintegral_mono fun ω ↦ pow_le_pow_left' ?_ 2).trans (hlim n)
    exact iSup₂_le fun s _ ↦ le_iSup (fun s ↦ ‖D s ω - N n s ω‖ₑ) s
  · filter_upwards [hdec.indistinguishable, hdec.zero_variation] with ω h1 h2 t
    rw [h1 t, h1 0, h2]
    ring

end Existence

section DecompositionConsequences

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Theorem 20.14 (i): two decompositions into a continuous local
martingale and a purely discontinuous semi-martingale have indistinguishable components. -/
theorem indistinguishable_continuous_add_purelyDiscontinuous_unique
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (Xc Xd Yc Yd : ℝ≥0 → Ω → ℝ) (hXc : IsContinuousLocalMartingale 𝓕 P Xc)
    (hXc0 : ∀ᵐ ω ∂P, Xc 0 ω = 0) (hXd : IsPurelyDiscontinuousSemimartingale 𝓕 P Xd)
    (hXdec : Indistinguishable P X fun t ω ↦ X 0 ω + Xc t ω + Xd t ω)
    (hYc : IsContinuousLocalMartingale 𝓕 P Yc) (hYc0 : ∀ᵐ ω ∂P, Yc 0 ω = 0)
    (hYd : IsPurelyDiscontinuousSemimartingale 𝓕 P Yd)
    (hYdec : Indistinguishable P X fun t ω ↦ X 0 ω + Yc t ω + Yd t ω) :
    Indistinguishable P Xc Yc ∧ Indistinguishable P Xd Yd := by
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ Xc t ω - Yc t ω
  have hZc : IsContinuousLocalMartingale 𝓕 P Z := by
    have h := IsContinuousLocalMartingale.add h𝓕 hXc (IsContinuousLocalMartingale.const_mul hYc (-1))
    exact IsContinuousLocalMartingale.congr h𝓕 h (.of_forall fun ω t ↦ by simp [Z]; ring)
  have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
    filter_upwards [hXc0, hYc0] with ω h1 h2
    simp [Z, h1, h2]
  have hZeq : Indistinguishable P Z fun t ω ↦ Yd t ω - Xd t ω := by
    filter_upwards [hXdec, hYdec] with ω h1 h2 t
    have ht1 := h1 t
    have ht2 := h2 t
    simp only [Z]
    linarith
  have hZpd : IsPurelyDiscontinuousSemimartingale 𝓕 P Z := by
    have h := isPurelyDiscontinuousSemimartingale_linear h𝓕 hYd hXd 1 (-1)
    apply IsPurelyDiscontinuousSemimartingale.congr h𝓕 h
    filter_upwards [hZeq] with ω hz t
    have ht := (hz t).symm
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using ht
  have hZconst := (isPurelyDiscontinuousSemimartingale_iff_of_isContinuousLocalMartingale h𝓕 hZc).1 hZpd
  have hZzero : Indistinguishable P Z fun _ _ ↦ 0 := by
    filter_upwards [hZconst, hZ0] with ω h1 h2 t
    rw [h1 t, h2]
  have hXcYc : Indistinguishable P Xc Yc := by
    filter_upwards [hZzero] with ω h t
    have := h t
    simp only [Z] at this
    linarith
  refine ⟨hXcYc, ?_⟩
  filter_upwards [hXdec, hYdec, hXcYc] with ω h1 h2 h3 t
  have ht1 := h1 t
  have ht2 := h2 t
  have ht3 := h3 t
  linarith

omit [𝓕.IsRightContinuous] in
/-- Step for [kallenberg2021], Theorem 20.14 (i): for a continuous semi-martingale with canonical
decomposition `M + A`, the centered martingale `M - M_0` is a continuous martingale part. -/
theorem isContinuousMartingalePart_of_isContinuousSemimartingaleDecomposition
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    IsContinuousMartingalePart 𝓕 P X fun t ω ↦ M t ω - M 0 ω := by
  have hXsemi : IsSemimartingale 𝓕 P X := ⟨M, A,
    { adapted := hdec.adapted
      isLocalMartingale := hdec.isContinuousLocalMartingale.toIsLocalMartingale
      isCadlag_martingale := hdec.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isCadlag
      adapted_variation := hdec.adapted_variation
      isCadlag_variation := hdec.continuous_variation.mono fun ω h ↦ h.isCadlag
      zero_variation := hdec.zero_variation
      hasLocallyFiniteVariation := hdec.hasLocallyFiniteVariation
      indistinguishable := hdec.indistinguishable }⟩
  have hApd : IsPurelyDiscontinuousSemimartingale 𝓕 P A :=
    isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation hdec.adapted_variation
      (hdec.continuous_variation.mono fun ω h ↦ h.isCadlag) hdec.hasLocallyFiniteVariation
  refine ⟨hXsemi, IsContinuousLocalMartingale.sub_initial hdec.isContinuousLocalMartingale,
    .of_forall fun ω ↦ sub_self _, IsPurelyDiscontinuousSemimartingale.congr h𝓕 hApd ?_⟩
  filter_upwards [hdec.indistinguishable, hdec.zero_variation] with ω h hA0 t
  rw [h t, h 0, hA0]
  ring

/-- [kallenberg2021], Theorem 20.14 (i) (Yoeurp, Meyer): a semi-martingale `X` is almost surely a
sum `X_0 + Xc + Xd`, where `Xc` is a continuous local martingale, `0` at time `0`, and `Xd` is a
purely discontinuous semi-martingale. Both processes are almost surely unique. -/
theorem exists_continuous_add_purelyDiscontinuous_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) :
    (∃ Xc Xd : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P Xc ∧ (∀ᵐ ω ∂P, Xc 0 ω = 0) ∧
      IsPurelyDiscontinuousSemimartingale 𝓕 P Xd ∧ Indistinguishable P X fun t ω ↦ X 0 ω + Xc t ω + Xd t ω) ∧
      ∀ Xc Xd Yc Yd : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P Xc → (∀ᵐ ω ∂P, Xc 0 ω = 0) →
        IsPurelyDiscontinuousSemimartingale 𝓕 P Xd → Indistinguishable P X (fun t ω ↦ X 0 ω + Xc t ω + Xd t ω) →
          IsContinuousLocalMartingale 𝓕 P Yc → (∀ᵐ ω ∂P, Yc 0 ω = 0) →
            IsPurelyDiscontinuousSemimartingale 𝓕 P Yd → Indistinguishable P X (fun t ω ↦ X 0 ω + Yc t ω + Yd t ω) →
              Indistinguishable P Xc Yc ∧ Indistinguishable P Xd Yd :=
  ⟨exists_continuous_add_purelyDiscontinuous h𝓕 hX, indistinguishable_continuous_add_purelyDiscontinuous_unique h𝓕⟩

/-- [kallenberg2021], Theorem 20.14 (i), for the relation `IsContinuousMartingalePart`: a
semi-martingale `X` has a continuous martingale part `X^c`, and it is almost surely unique. For a
continuous semi-martingale with canonical decomposition `M + A`, it is `M - M_0`. -/
theorem exists_isContinuousMartingalePart_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    (∃ Y : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P X Y) ∧
      (∀ Y Y' : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P X Y → IsContinuousMartingalePart 𝓕 P X Y' → Indistinguishable P Y Y') ∧
      ∀ M A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A →
        IsContinuousMartingalePart 𝓕 P X fun t ω ↦ M t ω - M 0 ω := by
  refine ⟨?_, fun Y Y' hY hY' ↦ ?_, fun M A hdec ↦ isContinuousMartingalePart_of_isContinuousSemimartingaleDecomposition h𝓕 hdec⟩
  · obtain ⟨Xc, Xd, hc, hc0, hd, hXeq⟩ := exists_continuous_add_purelyDiscontinuous h𝓕 hX
    refine ⟨Xc, hX, hc, hc0, IsPurelyDiscontinuousSemimartingale.congr h𝓕 hd ?_⟩
    filter_upwards [hXeq] with ω h t
    linarith [h t]
  · have h (Z : ℝ≥0 → Ω → ℝ) : Indistinguishable P X fun t ω ↦ X 0 ω + Z t ω + (X t ω - X 0 ω - Z t ω) :=
      .of_forall fun ω t ↦ by ring
    exact (indistinguishable_continuous_add_purelyDiscontinuous_unique h𝓕 _ _ _ _ hY.isContinuousLocalMartingale hY.zero
      hY.isPurelyDiscontinuous (h Y) hY'.isContinuousLocalMartingale hY'.zero hY'.isPurelyDiscontinuous (h Y')).1

end DecompositionConsequences

end Kallenberg.Internal.Semimartingales
