/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralJumps
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity

/-! # Chain rule, jumps and stopping for the integral

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Local boundedness -/

private lemma isLocallyBoundedPredictable_indicator_le_time {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsLocallyBoundedPredictable 𝓕 P V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  obtain ⟨σ, hσ, hb⟩ := hV.exists_localizing
  refine ⟨isPredictableProcess_indicator_le_time hV.isPredictableProcess hτ, σ, hσ, fun n ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb n
  refine ⟨C, ?_⟩
  filter_upwards [hC] with ω hω t ht htn
  by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) ≤ τ ω} from h)]
    exact hω t ht htn
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ τ ω} from h), abs_zero]
    exact (abs_nonneg _).trans (hω t ht htn)

/-! ### The chain rule -/

section ChainRule

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.4 (i), property (iii) of Theorem 20.2: `U · (V · X) = (U V) · X`,
for `U` and `V` locally bounded and predictable. -/
theorem isPredictableIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {X U V Y : ℝ≥0 → Ω → ℝ}
    (hU : IsLocallyBoundedPredictable 𝓕 P U) (hY : IsPredictableIntegral 𝓕 P X V Y) (Z : ℝ≥0 → Ω → ℝ) :
    IsPredictableIntegral 𝓕 P Y U Z ↔ IsPredictableIntegral 𝓕 P X (fun t ω ↦ U t ω * V t ω) Z := by
  obtain ⟨hV, M, A, I, hdec, hI, hYI⟩ := hY
  obtain ⟨hIl, hIc, -⟩ :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale hI.isLocalL2Martingale).1
  obtain ⟨hBa, hBc, hB0, hBv⟩ := finiteVariationIntegral_regular_of_isLocallyBoundedPredictable h𝓕
    hdec.adapted_variation hdec.isCadlag_variation hdec.hasLocallyFiniteVariation hV
  have hsum : IsSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) I (finiteVariationIntegral V A) :=
    { adapted := fun t ↦ (hIl.stronglyAdapted t).measurable.add (hBa t)
      isLocalMartingale := hIl
      isCadlag_martingale := hIc
      adapted_variation := hBa
      isCadlag_variation := hBc
      zero_variation := .of_forall hB0
      hasLocallyFiniteVariation := hBv
      indistinguishable := .of_forall fun _ _ ↦ rfl }
  have hYdec : IsSemimartingaleDecomposition 𝓕 P Y I (finiteVariationIntegral V A) :=
    IsSemimartingaleDecomposition.congr h𝓕 hsum hYI.symm
  have hI0 : IsLocalL2Martingale 𝓕 P (fun t ω ↦ I t ω - I 0 ω) :=
    isLocalL2Martingale_sub_initial h𝓕 hI.isLocalL2Martingale
  obtain ⟨K, hK⟩ := exists_isL2MartingaleIntegral h𝓕 hI0
    (isPredictableL2Integrand_of_isLocallyBoundedPredictable h𝓕 hI0 hU)
  have hK' : IsL2MartingaleIntegral 𝓕 P I U K :=
    (isL2MartingaleIntegral_sub_initial_iff h𝓕 hI.isLocalL2Martingale).1 hK
  have hKchain : IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω)
      (fun t ω ↦ U t ω * V t ω) K :=
    ((isL2MartingaleIntegral_chain_rule h𝓕 hU.isPredictableProcess hI).2 hK'.integrand K).1 hK'
  have hUV := IsLocallyBoundedPredictable.mul hU hV
  rw [isPredictableIntegral_iff h𝓕 hYdec hU hK Z,
    isPredictableIntegral_iff h𝓕 hdec hUV hKchain Z]
  have hpath : Indistinguishable P
      (fun t ω ↦ K t ω + finiteVariationIntegral U (finiteVariationIntegral V A) t ω)
      (fun t ω ↦ K t ω + finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) A t ω) := by
    filter_upwards [hdec.hasLocallyFiniteVariation, hdec.isCadlag_variation,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hUV] with ω hvar hcad hVi hUVi t
    apply congrArg (fun r : ℝ ↦ K t ω + r)
    exact pathIntegral_pathIntegral hvar hcad.isRightContinuous (hVi _ hvar hcad.isRightContinuous)
      (hUVi _ hvar hcad.isRightContinuous t)
  exact ⟨fun h ↦ h.trans hpath, fun h ↦ h.trans hpath.symm⟩

end ChainRule

/-! ### Jumps of the semimartingale integral -/

private lemma pathJump_sub_initial {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    pathJump (fun r ↦ x r - x 0) t = pathJump x t := by
  have h := pathJump_sub_of_isCadlag hx (IsCadlag.const (c := x 0)) t
  have hzero : pathJump (fun _ : ℝ≥0 ↦ x 0) t = 0 := by
    by_cases ht : t = 0
    · subst t
      exact Kallenberg.Internal.Compensator.pathJump_zero _
    · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      rw [pathJump, leftLim_eq_of_tendsto (h := hne) (tendsto_const_nhds (x := x 0)), sub_self]
  rw [hzero, sub_zero] at h
  exact h

section Jumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.4 (i), property (iv) of Theorem 20.2: `Δ(V · X) = V ΔX`, almost
surely at all times together. -/
theorem ae_pathJump_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPredictableIntegral 𝓕 P X V Y) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ Y s ω) t = V t ω * pathJump (fun s ↦ X s ω) t := by
  obtain ⟨hV, M, A, I, hdec, hI, hYI⟩ := hY
  obtain ⟨-, hIc, -⟩ :=
    (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hI.isLocalL2Martingale hI.isLocalL2Martingale).1
  obtain ⟨-, hBc, -, -⟩ := finiteVariationIntegral_regular_of_isLocallyBoundedPredictable h𝓕
    hdec.adapted_variation hdec.isCadlag_variation hdec.hasLocallyFiniteVariation hV
  filter_upwards [hYI, hdec.indistinguishable, hdec.isCadlag_martingale, hdec.isCadlag_variation, hIc, hBc,
    ae_pathJump_l2MartingaleIntegral h𝓕 hI, hdec.hasLocallyFiniteVariation,
    ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hV] with ω hYeq hXeq hMcad hAcad hIcad
    hBcad hjump hvar hVi t
  have hMJ : pathJump (fun s ↦ M s ω - M 0 ω) t = pathJump (fun s ↦ M s ω) t :=
    pathJump_sub_initial hMcad t
  have hBJ : pathJump (fun s ↦ finiteVariationIntegral V A s ω) t =
      V t ω * pathJump (fun s ↦ A s ω) t :=
    pathJump_pathIntegral hvar hAcad.isRightContinuous (hVi _ hvar hAcad.isRightContinuous t)
  have hYpath : (fun s ↦ Y s ω) = fun s ↦ I s ω + finiteVariationIntegral V A s ω := funext hYeq
  have hXpath : (fun s ↦ X s ω) = fun s ↦ M s ω + A s ω := funext hXeq
  rw [hYpath, pathJump_add_of_isCadlag hIcad hBcad, hjump t, hMJ, hBJ, hXpath,
    pathJump_add_of_isCadlag hMcad hAcad]
  ring

end Jumps

/-! ### Stopping -/

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.4 (i), property (v) of Theorem 20.2:
`(V · X)^τ = V · X^τ = (V 1_{[0, τ]}) · X` for every optional time `τ`. -/
theorem isPredictableIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPredictableIntegral 𝓕 P X V Y) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableIntegral 𝓕 P (stoppedProcess X τ) V (stoppedProcess Y τ) ∧
      IsPredictableIntegral 𝓕 P X (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess Y τ) := by
  obtain ⟨hV, M, A, I, hdec, hI, hYI⟩ := hY
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω := by
    filter_upwards [hdec.indistinguishable, hdec.isCadlag_martingale, hdec.isCadlag_variation] with ω h hM hA
    rw [show (fun t ↦ X t ω) = fun t ↦ M t ω + A t ω from funext h]
    exact hM.isRightContinuous.fun_add hA.isRightContinuous
  have hdecτ : IsSemimartingaleDecomposition 𝓕 P (stoppedProcess X τ) (stoppedProcess M τ) (stoppedProcess A τ) :=
    { adapted := fun t ↦ (stronglyAdapted_stoppedProcess_of_rc h𝓕
        (fun s ↦ (hdec.adapted s).stronglyMeasurable) hXrc hτ t).measurable
      isLocalMartingale := isLocalMartingale_stoppedProcess h𝓕 hdec.isLocalMartingale
        (hdec.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous) hτ
      isCadlag_martingale := hdec.isCadlag_martingale.mono fun ω h ↦ isCadlag_stoppedProcess h τ
      adapted_variation := fun t ↦ (stronglyAdapted_stoppedProcess_of_rc h𝓕
        (fun s ↦ (hdec.adapted_variation s).stronglyMeasurable)
        (hdec.isCadlag_variation.mono fun ω h ↦ h.isRightContinuous) hτ t).measurable
      isCadlag_variation := hdec.isCadlag_variation.mono fun ω h ↦ isCadlag_stoppedProcess h τ
      zero_variation := by
        filter_upwards [hdec.zero_variation] with ω h
        rw [stoppedProcess_zero_time, h]
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_stoppedProcess hdec.hasLocallyFiniteVariation
      indistinguishable := indistinguishable_stoppedProcess hdec.indistinguishable τ }
  obtain ⟨hIstop, hIind⟩ := isL2MartingaleIntegral_stoppedProcess h𝓕 hI hτ
  have hcenter : (fun t ω ↦ stoppedProcess M τ t ω - stoppedProcess M τ 0 ω) =
      stoppedProcess (fun t ω ↦ M t ω - M 0 ω) τ := by
    funext t ω
    rw [stoppedProcess_zero_time]
    rfl
  have hIstop' : IsL2MartingaleIntegral 𝓕 P
      (fun t ω ↦ stoppedProcess M τ t ω - stoppedProcess M τ 0 ω) V (stoppedProcess I τ) := by
    rw [hcenter]
    exact hIstop
  have hVind := isLocallyBoundedPredictable_indicator_le_time hV hτ
  constructor
  · refine (isPredictableIntegral_iff h𝓕 hdecτ hV hIstop' (stoppedProcess Y τ)).2 ?_
    filter_upwards [indistinguishable_stoppedProcess hYI τ, hdec.hasLocallyFiniteVariation,
      hdec.isCadlag_variation] with ω h hvar hcad t
    calc
      stoppedProcess Y τ t ω = stoppedProcess (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) τ t ω := h t
      _ = stoppedProcess I τ t ω + stoppedProcess (finiteVariationIntegral V A) τ t ω := rfl
      _ = stoppedProcess I τ t ω + finiteVariationIntegral V (stoppedProcess A τ) t ω := by
        rw [finiteVariationIntegral_stoppedProcess hvar hcad.isRightContinuous]
  · refine (isPredictableIntegral_iff h𝓕 hdec hVind hIind (stoppedProcess Y τ)).2 ?_
    filter_upwards [indistinguishable_stoppedProcess hYI τ] with ω h t
    calc
      stoppedProcess Y τ t ω = stoppedProcess (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) τ t ω := h t
      _ = stoppedProcess I τ t ω + stoppedProcess (finiteVariationIntegral V A) τ t ω := rfl
      _ = stoppedProcess I τ t ω + finiteVariationIntegral
          (fun s ω ↦ {ω | (s : WithTop ℝ≥0) ≤ τ ω}.indicator (V s) ω) A t ω := by
        rw [finiteVariationIntegral_indicator_le_time]

end Stopping

end Kallenberg.Internal.Semimartingales
