/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Compensator.DoobMeyer
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation

/-! # Special semimartingales and the canonical decomposition

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Theorem 20.4: if `X = M + A` where the variation of `A` is locally
integrable, and `B` is the compensator of `A`, then `X = (M + A - B) + B` is a canonical
decomposition of `X`. -/
theorem isSpecialSemimartingaleDecomposition_of_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X M A B : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hB : IsSignedCompensator 𝓕 P A B) :
    IsSpecialSemimartingaleDecomposition 𝓕 P X (fun t ω ↦ M t ω + A t ω - B t ω) B := by
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω :=
    hX.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
  have hABrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω - B t ω := by
    filter_upwards [hX.isCadlag_variation, hB.isCadlag_compensator] with ω hA hB'
    exact hA.isRightContinuous.fun_sub hB'.isRightContinuous
  have hM' : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω + A t ω - B t ω := by
    have h := IsLocalMartingale.add h𝓕 hX.isLocalMartingale hB.isLocalMartingale hMrc hABrc
    refine IsLocalMartingale.congr_indistinguishable h𝓕 h ?_
    filter_upwards [] with ω t
    ring
  have hM'cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω + A t ω - B t ω := by
    filter_upwards [hX.isCadlag_martingale, hX.isCadlag_variation, hB.isCadlag_compensator] with ω hM hA hB'
    exact (hM.fun_add hA).fun_sub hB'
  have hBad : Adapted 𝓕 B := by
    obtain ⟨V, hV, hBV⟩ := hB.isPredictableProcess
    exact (stronglyAdapted_of_indistinguishable h𝓕 hV.stronglyAdapted hBV.symm).adapted
  refine ⟨{
    adapted := hX.adapted
    isLocalMartingale := hM'
    isCadlag_martingale := hM'cad
    adapted_variation := hBad
    isCadlag_variation := hB.isCadlag_compensator
    zero_variation := hB.zero
    hasLocallyFiniteVariation := hB.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
    indistinguishable := ?_ }, hB.isPredictableProcess, hB.hasLocallyIntegrableVariation⟩
  filter_upwards [hX.indistinguishable] with ω hω t
  rw [hω t]
  ring

omit [𝓕.IsRightContinuous] in
/-- The difference of two adapted processes of locally integrable variation has locally integrable
variation. -/
private lemma hasLocallyIntegrableVariation_sub_of_adapted (h𝓕 : 𝓕.IsCompleteFor P) {A B : ℝ≥0 → Ω → ℝ}
    (hAad : Adapted 𝓕 A) (hAcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    (hAvar : HasLocallyIntegrableVariation 𝓕 P A)
    (hBvar : HasLocallyIntegrableVariation 𝓕 P B) :
    HasLocallyIntegrableVariation 𝓕 P fun t ω ↦ A t ω - B t ω := by
  constructor
  · exact hasLocallyFiniteVariation_sub hAvar.hasLocallyFiniteVariation hBvar.hasLocallyFiniteVariation
  · obtain ⟨σ, hσ, hσint⟩ := hAvar.exists_localizing
    obtain ⟨τ, hτ, hτint⟩ := hBvar.exists_localizing
    let ρ : ℕ → Ω → WithTop ℝ≥0 := min σ τ
    have hρ : IsLocalizingSequence 𝓕 ρ P := hσ.min hτ
    have hρleft : ∀ n ω, ρ n ω ≤ σ n ω := fun n ω ↦ min_le_left _ _
    have hρright : ∀ n ω, ρ n ω ≤ τ n ω := fun n ω ↦ min_le_right _ _
    refine ⟨ρ, hρ, fun n ↦ ?_⟩
    have hAmeas : AEMeasurable
        (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ) P :=
      aemeasurable_eVariationOn_stoppedProcess_of_adapted h𝓕 hAad hAcad (hρ.isStoppingTime n)
    have hpoint : ∀ ω,
        eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ A t ω - B t ω) (ρ n) t ω) Set.univ ≤
          eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ +
            eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ := by
      intro ω
      have hstop : (fun t ↦ stoppedProcess (fun t ω ↦ A t ω - B t ω) (ρ n) t ω) =
          fun t ↦ stoppedProcess A (ρ n) t ω - stoppedProcess B (ρ n) t ω := by
        funext t
        rfl
      have hneg : eVariationOn (fun t ↦ - stoppedProcess B (ρ n) t ω) Set.univ =
          eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ := by
        simp only [eVariationOn, edist_neg_neg]
      calc
        eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ A t ω - B t ω) (ρ n) t ω) Set.univ
            = eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω + -stoppedProcess B (ρ n) t ω) Set.univ := by
                rw [hstop]
                simp only [sub_eq_add_neg]
        _ ≤ eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ +
              eVariationOn (fun t ↦ - stoppedProcess B (ρ n) t ω) Set.univ :=
              eVariationOn_add_le _ _ _
        _ = eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ +
              eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ := by rw [hneg]
    have hAmono :
        (∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ ∂P) ≤
          ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      exact eVariationOn_stoppedProcess_mono (A := A) (ω := ω) (σ := ρ n) (τ := σ n) (hρleft n ω)
    have hBmono :
        (∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ ∂P) ≤
          ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      exact eVariationOn_stoppedProcess_mono (A := B) (ω := ω) (σ := ρ n) (τ := τ n) (hρright n ω)
    calc
      ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ A t ω - B t ω) (ρ n) t ω) Set.univ ∂P
          ≤ ∫⁻ ω, (eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ +
              eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ) ∂P :=
            lintegral_mono hpoint
      _ = (∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (ρ n) t ω) Set.univ ∂P) +
            (∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess B (ρ n) t ω) Set.univ ∂P) :=
          lintegral_add_left' hAmeas _
      _ ≤ (∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (σ n) t ω) Set.univ ∂P) +
            (∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess B (τ n) t ω) Set.univ ∂P) :=
          add_le_add hAmono hBmono
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hσint n, hτint n⟩

/-- [kallenberg2021], before Theorem 20.4: `X` is a special semi-martingale iff it has a
decomposition `M + A` where the variation of `A` is locally integrable. The canonical decomposition
is almost surely unique. -/
theorem isSpecialSemimartingale_iff_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    (IsSpecialSemimartingale 𝓕 P X ↔ ∃ M A : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A ∧
      HasLocallyIntegrableVariation 𝓕 P A) ∧
      ∀ M A M' A' : ℝ≥0 → Ω → ℝ, IsSpecialSemimartingaleDecomposition 𝓕 P X M A →
        IsSpecialSemimartingaleDecomposition 𝓕 P X M' A' → Indistinguishable P M M' ∧ Indistinguishable P A A' := by
  constructor
  · constructor
    · rintro ⟨M, A, hMA⟩
      exact ⟨M, A, hMA.toIsSemimartingaleDecomposition, hMA.hasLocallyIntegrableVariation⟩
    · rintro ⟨M, A, hMA, hvar⟩
      obtain ⟨B, hB⟩ := (exists_isSignedCompensator_and_unique h𝓕).1 A hMA.adapted_variation
        hMA.isCadlag_variation hvar
      exact ⟨fun t ω ↦ M t ω + A t ω - B t ω, B,
        isSpecialSemimartingaleDecomposition_of_isSignedCompensator h𝓕 hMA hB⟩
  · intro M A M' A' h h'
    let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ A t ω - A' t ω
    have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω := by
      filter_upwards [h.isCadlag_variation, h'.isCadlag_variation] with ω hA hA'
      exact hA.fun_sub hA'
    have hDpred : IsPredictableProcess 𝓕 P D := by
      obtain ⟨V, hV, hAV⟩ := h.isPredictableProcess
      obtain ⟨V', hV', hAV'⟩ := h'.isPredictableProcess
      refine ⟨fun t ω ↦ V t ω - V' t ω, Kallenberg.Internal.Compensator.isStronglyPredictable_sub hV hV', ?_⟩
      filter_upwards [hAV, hAV'] with ω h1 h2 t
      dsimp [D]
      rw [h1 t, h2 t]
    have hArcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω :=
      h.isCadlag_variation.mono fun ω hω ↦ hω.isRightContinuous
    have hA'rcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A' t ω :=
      h'.isCadlag_variation.mono fun ω hω ↦ hω.isRightContinuous
    have hDvar : HasLocallyIntegrableVariation 𝓕 P D :=
      hasLocallyIntegrableVariation_sub_of_adapted h𝓕 h.adapted_variation hArcad
        h.hasLocallyIntegrableVariation h'.hasLocallyIntegrableVariation
    have hDzero : ∀ᵐ ω ∂P, D 0 ω = 0 := by
      filter_upwards [h.zero_variation, h'.zero_variation] with ω h0 h0'
      dsimp [D]
      rw [h0, h0', sub_self]
    have hzeroLM : IsLocalMartingale 𝓕 P (0 : ℝ≥0 → Ω → ℝ) :=
      (isLocalMartingale_examples (P := P) (𝓕 := 𝓕)).2 0 measurable_const
    have hDselfLM : IsLocalMartingale 𝓕 P fun t ω ↦ D t ω - D t ω := by
      refine IsLocalMartingale.congr_indistinguishable h𝓕 hzeroLM ?_
      filter_upwards [] with ω t
      simp
    have hDself : IsSignedCompensator 𝓕 P D D := {
      isCadlag := hDcad
      isPredictableProcess := hDpred
      isCadlag_compensator := hDcad
      zero := hDzero
      hasLocallyIntegrableVariation := hDvar
      isLocalMartingale := hDselfLM
    }
    have hzeroPred : IsPredictableProcess 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := by
      refine ⟨fun _ _ ↦ 0, ?_, .of_forall fun _ _ ↦ rfl⟩
      have hmeas : Measurable[𝓕.predictable]
          (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := measurable_const
      exact hmeas.stronglyMeasurable
    have hzeroVar : HasLocallyIntegrableVariation 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := by
      refine ⟨hasLocallyFiniteVariation_zero (P := P), ?_⟩
      refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
      simp only [stoppedProcess_const_top]
      have hconst : eVariationOn (fun _ : ℝ≥0 => (0 : ℝ)) Set.univ = 0 :=
        eVariationOn.constant_on (by simp)
      simp [hconst]
    have hMsubM' : IsLocalMartingale 𝓕 P fun t ω ↦ M' t ω - M t ω :=
      IsLocalMartingale.sub h𝓕 h'.isLocalMartingale h.isLocalMartingale
        (h'.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous)
        (h.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous)
    have hDind : Indistinguishable P D fun t ω ↦ M' t ω - M t ω := by
      filter_upwards [h.indistinguishable, h'.indistinguishable] with ω h1 h2 t
      have h1t := h1 t
      have h2t := h2 t
      dsimp [D]
      linarith
    have hD_0LM : IsLocalMartingale 𝓕 P fun t ω ↦ D t ω - (0 : ℝ≥0 → Ω → ℝ) t ω := by
      refine IsLocalMartingale.congr_indistinguishable h𝓕 hMsubM' ?_
      filter_upwards [hDind] with ω hω t
      simpa using (hω t).symm
    have hDzeroComp : IsSignedCompensator 𝓕 P D (0 : ℝ≥0 → Ω → ℝ) := {
      isCadlag := hDcad
      isPredictableProcess := hzeroPred
      isCadlag_compensator := .of_forall fun _ ↦ IsCadlag.const
      zero := .of_forall fun _ ↦ rfl
      hasLocallyIntegrableVariation := hzeroVar
      isLocalMartingale := hD_0LM
    }
    have hD0 := indistinguishable_of_isSignedCompensator h𝓕 hDself hDzeroComp
    have hAA' : Indistinguishable P A A' := by
      filter_upwards [hD0] with ω hω t
      have h := hω t
      simp only [D, Pi.zero_apply] at h
      exact sub_eq_zero.mp h
    have hMM' : Indistinguishable P M M' := by
      filter_upwards [h.indistinguishable, h'.indistinguishable, hAA'] with ω h1 h2 h3 t
      have h1t := h1 t
      have h2t := h2 t
      have h3t := h3 t
      linarith
    exact ⟨hMM', hAA'⟩

/-- [kallenberg2021], before Theorem 20.4: a local sub-martingale with right-continuous paths is a
special semi-martingale. The predictable part of its canonical decomposition is almost surely
nondecreasing. -/
theorem isSpecialSemimartingale_of_isLocalSubmartingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale 𝓕 P X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    ∃ M A : ℝ≥0 → Ω → ℝ, IsSpecialSemimartingaleDecomposition 𝓕 P X M A ∧ ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω := by
  obtain ⟨⟨A, hAcomp⟩, -⟩ := exists_isCompensator_and_unique h𝓕 hX hrc
  have hAinc := hAcomp.isIncreasingProcess
  have hAsigned : IsSignedCompensator 𝓕 P X A :=
    (isSignedCompensator_iff_isCompensator h𝓕 hAinc).2 hAcomp
  have hMrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω - A t ω := by
    filter_upwards [hrc] with ω hω
    exact hω.fun_sub (hAinc.isRightContinuous ω)
  have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω :=
    .of_forall fun ω ↦ Kallenberg.Internal.PointProcesses.isCadlag_of_monotone_isRightContinuous (hAinc.mono ω) (hAinc.isRightContinuous ω)
  refine ⟨fun t ω ↦ X t ω - A t ω, A, ⟨{
    adapted := hX.adapted
    isLocalMartingale := hAcomp.isLocalMartingale
    isCadlag_martingale := ae_isCadlag_of_isLocalMartingale hAcomp.isLocalMartingale hMrc
    adapted_variation := hAinc.adapted
    isCadlag_variation := hAcad
    zero_variation := .of_forall hAinc.zero
    hasLocallyFiniteVariation := hAsigned.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
    indistinguishable := by
      filter_upwards [] with ω t
      ring
    isPredictableProcess := hAsigned.isPredictableProcess
    hasLocallyIntegrableVariation := hAsigned.hasLocallyIntegrableVariation }, ?_⟩⟩
  exact .of_forall hAinc.mono

end Kallenberg.Internal.Semimartingales
