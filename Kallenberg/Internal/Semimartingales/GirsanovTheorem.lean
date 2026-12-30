/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.VariationIntegrationByParts
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.DensityProcessChecks
public import Kallenberg.Internal.Semimartingales.DensityLowerBound
public import Kallenberg.Internal.Semimartingales.PredictableIntegralMeasurability
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.PredictableLeftLimits
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.SemimartingalePaths

/-! # Change of measure for local martingales (Theorem 20.9)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Transfer of stopped martingales from `P` to `Q` -/

section Transfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- If the process stopped at `σ` is adapted, its values are measurable for the σ-field at `σ`. -/
theorem measurable_ambientSpace_stoppedProcess {Y : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    (hY : StronglyAdapted 𝓕 (stoppedProcess Y σ)) (t : ℝ≥0) : Measurable[hσ.ambientSpace] (stoppedProcess Y σ t) := by
  intro B hB
  refine ⟨𝓕.le t _ ((hY t).measurable hB), fun u ↦ ?_⟩
  rcases le_total t u with h | h
  · exact (𝓕.mono h _ ((hY t).measurable hB)).inter (hσ u)
  · have he : stoppedProcess Y σ t ⁻¹' B ∩ {ω | σ ω ≤ (u : WithTop ℝ≥0)} =
        stoppedProcess Y σ u ⁻¹' B ∩ {ω | σ ω ≤ (u : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_congr_left_iff]
      intro hω
      rw [stoppedProcess_eq_of_ge hω, stoppedProcess_eq_of_ge (hω.trans (WithTop.coe_le_coe.2 h))]
    rw [he]
    exact ((hY u).measurable hB).inter (hσ u)

variable [𝓕.IsRightContinuous]

/-- For a density process `Z` and an optional time `σ`, the measures `Q` and `Z_{σ ∧ t} · P` agree
on the events of `𝓕 t` that are also in the σ-field at `σ`. -/
theorem measure_eq_setLIntegral_stoppedProcess_of_isDensityProcess {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 t] A)
    (hAσ : MeasurableSet[hσ.ambientSpace] A) : Q A = ∫⁻ ω in A, ENNReal.ofReal (stoppedProcess Z σ t ω) ∂P := by
  have hσm : hσ.ambientSpace ≤ m := fun B hB ↦ hB.1
  have hmart := (martingale_and_integral_eq_one_of_isDensityProcess hZ).1
  obtain ⟨hint, hcond⟩ := integrable_and_stoppedProcess_ae_eq_condExp hmart
    (hZ.isCadlag.mono fun ω h ↦ h.isRightContinuous) hσ t
  have hnn : 0 ≤ᵐ[P] stoppedProcess Z σ t := by
    filter_upwards [hcond, condExp_nonneg (m := hσ.ambientSpace) (hZ.nonneg t)] with ω h1 h2
    rw [h1]
    exact h2
  have h1 : ∫ ω in A, stoppedProcess Z σ t ω ∂P = ∫ ω in A, Z t ω ∂P := by
    rw [setIntegral_congr_ae (hσm A hAσ) (hcond.mono fun ω h _ ↦ h)]
    exact setIntegral_condExp hσm (hmart.integrable t) hAσ
  rw [hZ.measure_eq t A hA, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_restrict_of_ae hnn), h1,
    ofReal_integral_eq_lintegral_ofReal (hmart.integrable t).integrableOn (ae_restrict_of_ae (hZ.nonneg t))]

/-- For a density process `Z`, an optional time `σ` and `f` measurable for `𝓕 t` and for the σ-field
at `σ`: if `Z_{σ ∧ t} f` is integrable for `P`, then `f` is integrable for `Q`; and the integrals
are equal. -/
theorem integrable_and_integral_eq_of_isDensityProcess_stoppedProcess {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (t : ℝ≥0) {f : Ω → ℝ} (hf : Measurable[𝓕 t] f)
    (hfσ : Measurable[hσ.ambientSpace] f) :
    (Integrable (fun ω ↦ stoppedProcess Z σ t ω * f ω) P → Integrable f Q) ∧
      ∫ ω, f ω ∂Q = ∫ ω, stoppedProcess Z σ t ω * f ω ∂P := by
  have hσm : hσ.ambientSpace ≤ m := fun B hB ↦ hB.1
  have hmart := (martingale_and_integral_eq_one_of_isDensityProcess hZ).1
  obtain ⟨hint, hcond⟩ := integrable_and_stoppedProcess_ae_eq_condExp hmart
    (hZ.isCadlag.mono fun ω h ↦ h.isRightContinuous) hσ t
  have hnn : 0 ≤ᵐ[P] stoppedProcess Z σ t := by
    filter_upwards [hcond, condExp_nonneg (m := hσ.ambientSpace) (hZ.nonneg t)] with ω h1 h2
    rw [h1]
    exact h2
  have hG : 𝓕 t ⊓ hσ.ambientSpace ≤ m := inf_le_left.trans (𝓕.le t)
  have hfG : StronglyMeasurable[𝓕 t ⊓ hσ.ambientSpace] f :=
    Measurable.stronglyMeasurable fun B hB ↦ MeasurableSpace.measurableSet_inf.2 ⟨hf hB, hfσ hB⟩
  have hdm : AEMeasurable (fun ω ↦ ENNReal.ofReal (stoppedProcess Z σ t ω)) P :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have htrim : Q.trim hG = (P.withDensity fun ω ↦ ENNReal.ofReal (stoppedProcess Z σ t ω)).trim hG := by
    refine @Measure.ext _ (𝓕 t ⊓ hσ.ambientSpace) _ _ fun A hA ↦ ?_
    obtain ⟨hA1, hA2⟩ := MeasurableSpace.measurableSet_inf.1 hA
    rw [trim_measurableSet_eq hG hA, trim_measurableSet_eq hG hA, withDensity_apply _ (hG A hA)]
    exact measure_eq_setLIntegral_stoppedProcess_of_isDensityProcess hZ hσ t hA1 hA2
  have hlt : ∀ᵐ ω ∂P, ENNReal.ofReal (stoppedProcess Z σ t ω) < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsm : (fun ω ↦ (ENNReal.ofReal (stoppedProcess Z σ t ω)).toReal • f ω) =ᵐ[P]
      fun ω ↦ stoppedProcess Z σ t ω * f ω := by
    filter_upwards [hnn] with ω h
    rw [ENNReal.toReal_ofReal h, smul_eq_mul]
  constructor
  · intro h
    refine integrable_of_integrable_trim hG ?_
    rw [htrim]
    refine Integrable.trim hG ?_ hfG
    rw [integrable_withDensity_iff_integrable_smul₀' hdm hlt]
    exact h.congr hsm.symm
  · rw [integral_trim hG hfG, htrim, ← integral_trim hG hfG, integral_withDensity_eq_integral_toReal_smul₀ hdm hlt]
    exact integral_congr_ae hsm

/-- Step for [kallenberg2021], Lemma 19.18 (v), from `P` to `Q`, for one optional time: let `Z` be a
density process of `Q` with respect to `P`, `σ` an optional time, and `Y` a process, `0` at time
`0`, with `Y^σ` adapted. If `(Z Y)^σ - (Z Y)_0` is a martingale for `P`, then `Y^σ` is a martingale
for `Q`. No completeness is needed. -/
theorem isLocalMartingale_of_mul_isDensityProcess {Z Y : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hY : StronglyAdapted 𝓕 (stoppedProcess Y σ))
    (hY₀ : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hmart : Martingale (fun t ω ↦ stoppedProcess (fun s ω ↦ Z s ω * Y s ω) σ t ω - Z 0 ω * Y 0 ω) 𝓕 P) :
    Martingale (stoppedProcess Y σ) 𝓕 Q := by
  have hae (t : ℝ≥0) : (fun ω ↦ stoppedProcess (fun s ω ↦ Z s ω * Y s ω) σ t ω - Z 0 ω * Y 0 ω) =ᵐ[P]
      fun ω ↦ stoppedProcess Z σ t ω * stoppedProcess Y σ t ω := by
    filter_upwards [hY₀] with ω h
    rw [h, mul_zero, sub_zero]
    rfl
  have hintP (t : ℝ≥0) : Integrable (fun ω ↦ stoppedProcess Z σ t ω * stoppedProcess Y σ t ω) P :=
    (hmart.integrable t).congr (hae t)
  have hYσ (t : ℝ≥0) := measurable_ambientSpace_stoppedProcess hσ hY t
  have hintQ (t : ℝ≥0) : Integrable (stoppedProcess Y σ t) Q :=
    (integrable_and_integral_eq_of_isDensityProcess_stoppedProcess hZ hσ t (hY t).measurable (hYσ t)).1 (hintP t)
  refine ⟨hY, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hintQ t) (fun A _ _ ↦ (hintQ s).integrableOn)
    (fun A hA _ ↦ ?_) (hY s).aestronglyMeasurable).symm
  have hSs : MeasurableSet[𝓕 s] {ω | (s : WithTop ℝ≥0) < σ ω} := by
    have h : {ω | (s : WithTop ℝ≥0) < σ ω} = {ω | σ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
      ext ω
      exact (not_le (a := σ ω) (b := (s : WithTop ℝ≥0))).symm
    rw [h]
    exact (hσ s).compl
  have hBs : MeasurableSet[𝓕 s] (A ∩ {ω | (s : WithTop ℝ≥0) < σ ω}) := hA.inter hSs
  have hBσ : MeasurableSet[hσ.ambientSpace] (A ∩ {ω | (s : WithTop ℝ≥0) < σ ω}) := by
    refine ⟨𝓕.le s _ hBs, fun u ↦ ?_⟩
    rcases le_total s u with h | h
    · exact (𝓕.mono h _ hBs).inter (hσ u)
    · have he : A ∩ {ω | (s : WithTop ℝ≥0) < σ ω} ∩ {ω | σ ω ≤ (u : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        exact fun hω ↦ (WithTop.coe_le_coe.2 h).trans_lt hω.2
      rw [he]
      exact @MeasurableSet.empty Ω (𝓕 u)
  -- the integrals over the event where `σ` is not reached at time `s`
  have hB (r : ℝ≥0) (hsr : s ≤ r) : ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < σ ω}, stoppedProcess Y σ r ω ∂Q =
      ∫ ω in A ∩ {ω | (s : WithTop ℝ≥0) < σ ω},
        (stoppedProcess (fun s ω ↦ Z s ω * Y s ω) σ r ω - Z 0 ω * Y 0 ω) ∂P := by
    have h1 := (integrable_and_integral_eq_of_isDensityProcess_stoppedProcess hZ hσ r
      (f := (A ∩ {ω | (s : WithTop ℝ≥0) < σ ω}).indicator (stoppedProcess Y σ r))
      ((hY r).measurable.indicator (𝓕.mono hsr _ hBs)) ((hYσ r).indicator hBσ)).2
    rw [integral_indicator (𝓕.le s _ hBs)] at h1
    rw [h1, ← integral_indicator (𝓕.le s _ hBs)]
    refine integral_congr_ae ?_
    filter_upwards [hae r] with ω h
    by_cases hω : ω ∈ A ∩ {ω | (s : WithTop ℝ≥0) < σ ω}
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  rw [← integral_inter_add_sdiff (𝓕.le s _ hSs) (hintQ s).integrableOn,
    ← integral_inter_add_sdiff (𝓕.le s _ hSs) (hintQ t).integrableOn, hB s le_rfl, hB t hst,
    hmart.setIntegral_eq hst hBs]
  congr 1
  refine setIntegral_congr_fun ((𝓕.le s _ hA).diff (𝓕.le s _ hSs)) fun ω hω ↦ ?_
  have h : σ ω ≤ (s : WithTop ℝ≥0) := not_lt.1 hω.2
  change stoppedProcess Y σ s ω = stoppedProcess Y σ t ω
  rw [stoppedProcess_eq_of_ge h, stoppedProcess_eq_of_ge (h.trans (WithTop.coe_le_coe.2 hst))]

end Transfer

/-! ### The compensated product, for `P` -/

section Compensated

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
private lemma stronglyAdapted_of_isPredictableProcess (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsPredictableProcess 𝓕 P A) : StronglyAdapted 𝓕 A := by
  obtain ⟨A', hA', hAA'⟩ := hA
  exact stronglyAdapted_of_indistinguishable h𝓕 hA'.stronglyAdapted hAA'.symm

variable [𝓕.IsRightContinuous]

/-- For `X`, `Z` adapted and `D` adapted of locally finite variation, with regular paths almost
surely, the process `X - Z_-⁻¹ · D`, stopped at any optional time, is adapted. The integral need not
exist: its values are then those of the total function `finiteVariationIntegral`. -/
theorem stronglyAdapted_stoppedProcess_sub_finiteVariationIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X Z D : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hZ : StronglyAdapted 𝓕 Z) (hZcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω)
    (hD : StronglyAdapted 𝓕 D) (hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω) (hDv : HasLocallyFiniteVariation P D)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕
      (stoppedProcess (fun t ω ↦ X t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω) τ) := by
  obtain ⟨D', hD', hD'cad, hD'v, hDD'⟩ := exists_isCadlag_indistinguishable_of_ae h𝓕 (fun t ↦ (hD t).measurable) hDcad hDv
  obtain ⟨V', hV', hVV'⟩ :=
    (isLocallyBoundedPredictable_leftLimProcess h𝓕 (fun t ↦ (hZ t).measurable) hZcad).isPredictableProcess
  have hprog : IsStronglyProgressive 𝓕 fun s ω ↦ (V' s ω)⁻¹ := fun t ↦
    (hV'.isStronglyProgressive t).measurable.inv.stronglyMeasurable
  have hD'τ : StronglyAdapted 𝓕 (stoppedProcess D' τ) :=
    stronglyAdapted_stoppedProcess_of_rc h𝓕 (fun t ↦ (hD' t).stronglyMeasurable)
      (.of_forall fun ω ↦ (hD'cad ω).isRightContinuous) hτ
  have hG : Adapted 𝓕 (finiteVariationIntegral (fun s ω ↦ (V' s ω)⁻¹) (stoppedProcess D' τ)) :=
    adapted_finiteVariationIntegral_of_isCadlag (fun t ↦ (hD'τ t).measurable)
      (fun ω ↦ isRightContinuous_stoppedProcess (hD'cad ω).isRightContinuous τ)
      (fun ω ↦ locallyBoundedVariationOn_stoppedProcess (hD'v ω) τ) hprog
  have hXτ := stronglyAdapted_stoppedProcess_of_rc h𝓕 hX hXrc hτ
  refine stronglyAdapted_of_indistinguishable h𝓕
    (X := fun t ω ↦ stoppedProcess X τ t ω - finiteVariationIntegral (fun s ω ↦ (V' s ω)⁻¹) (stoppedProcess D' τ) t ω)
    (fun t ↦ (hXτ t).sub (hG t).stronglyMeasurable) ?_
  filter_upwards [hDD', hVV'] with ω h1 h2 t
  rw [finiteVariationIntegral_stoppedProcess (hD'v ω) (hD'cad ω).isRightContinuous]
  have h3 : (fun s ↦ D s ω) = fun s ↦ D' s ω := funext h1
  have h4 : (fun s ↦ (leftLimProcess Z s ω)⁻¹) = fun s ↦ (V' s ω)⁻¹ := funext fun s ↦ by rw [h2 s]
  simp only [stoppedProcess, finiteVariationIntegral, h3, h4]

/-- Step for [kallenberg2021], Theorem 20.9: if `Z_- ≥ c > 0` on `(0, T]`, for an optional time `T`,
then the process `Z (M - M_0 - Z_-⁻¹ · D)`, stopped at `T`, is a local martingale for `P`. Here `Z`
and `M` are regular local martingales and `D` is a compensator of `C = [M, Z]`. -/
theorem isLocalMartingale_stoppedProcess_mul_sub_integral (h𝓕 : 𝓕.IsCompleteFor P) {Z M C D : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalMartingale 𝓕 P Z) (hZcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω)
    (hM : IsLocalMartingale 𝓕 P M) (hC : IsOptionalCovariation 𝓕 P M Z C) (hD : IsSignedCompensator 𝓕 P C D)
    {c : ℝ} (hc : 0 < c) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime 𝓕 T)
    (hle : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ T ω → c ≤ leftLimProcess Z s ω) :
    IsLocalMartingale 𝓕 P (stoppedProcess (fun t ω ↦ Z t ω *
      (M t ω - M 0 ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω)) T) := by
  have hZsem : IsSemimartingale 𝓕 P Z := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 Z hZ hZcad
  have hDv := hD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  obtain ⟨I, J, hI, hJ, hCeq⟩ := hC
  have hMsem : IsSemimartingale 𝓕 P M := by
    obtain ⟨-, N, B, -, hdec, -, -⟩ := hJ
    exact ⟨N, B, hdec⟩
  -- the integrand `(Z_- ∨ c)⁻¹` is bounded, and equal to `Z_-⁻¹` on `(0, T]`
  let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ (max (leftLimProcess Z s ω) c)⁻¹
  have hVle (s : ℝ≥0) (ω : Ω) : ‖V s ω‖ ≤ c⁻¹ := by
    have h : 0 < max (leftLimProcess Z s ω) c := lt_max_of_lt_right hc
    rw [Real.norm_of_nonneg (inv_nonneg.2 h.le)]
    exact inv_anti₀ hc (le_max_right _ _)
  obtain ⟨V', hV', hVV'⟩ : IsPredictableProcess 𝓕 P V := by
    obtain ⟨W, hW, hZW⟩ := (isLocallyBoundedPredictable_leftLimProcess h𝓕 (fun t ↦ (hZ.stronglyAdapted t).measurable)
      hZcad).isPredictableProcess
    refine ⟨fun s ω ↦ (max (W s ω) c)⁻¹, ?_, ?_⟩
    · exact (Measurable.inv (Measurable.max (StronglyMeasurable.measurable hW) measurable_const)).stronglyMeasurable
    · filter_upwards [hZW] with ω h s
      simp only [V, h s]
  have hVint : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ D s ω) := by
    filter_upwards [hVV', hDv, hD.isCadlag_compensator] with ω h1 h2 h3 t
    have hm : Measurable fun s ↦ V s ω := by
      rw [show (fun s ↦ V s ω) = fun s ↦ V' s ω from funext h1]
      exact measurable_section_of_isStronglyProgressive hV'.isStronglyProgressive ω
    exact Measure.integrableOn_of_bounded (pathVariationMeasure_Ioc_lt_top h2 h3.isRightContinuous t).ne
      hm.aestronglyMeasurable (.of_forall fun s ↦ hVle s ω)
  have hGpred : IsPredictableProcess 𝓕 P (finiteVariationIntegral V D) :=
    isPredictableProcess_finiteVariationIntegral h𝓕 hD.isCadlag_compensator hDv hD.isPredictableProcess ⟨V', hV', hVV'⟩
      (hVint.mono fun ω h t ↦ (h t).2)
  have hGv : HasLocallyFiniteVariation P (finiteVariationIntegral V D) := by
    filter_upwards [hVint, hDv, hD.isCadlag_compensator] with ω h1 h2 h3
    exact locallyBoundedVariationOn_pathIntegral h2 h3.isRightContinuous h1
  have hGrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ finiteVariationIntegral V D t ω := by
    filter_upwards [hVint, hDv, hD.isCadlag_compensator] with ω h1 h2 h3
    exact isRightContinuous_pathIntegral h2 h3.isRightContinuous h1
  have hGcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ finiteVariationIntegral V D t ω := by
    filter_upwards [hGv, hGrc] with ω h1 h2 using isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn h1 h2
  -- integration by parts
  obtain ⟨hGlb, hparts⟩ := indistinguishable_mul_of_isPredictableProcess h𝓕 hZsem hGpred hGcad hGv
  obtain ⟨⟨K, hK⟩, -, hKsem⟩ := exists_isPredictableIntegral_and_unique h𝓕 hZsem hGlb
  have hrc {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω :=
    (ae_isCadlag_of_isSemimartingale hX).mono fun ω h ↦ h.isRightContinuous
  have hIrc := hrc ((exists_isPredictableIntegral_and_unique h𝓕 hZsem hI.1).2.2 I hI).1
  have hJrc := hrc ((exists_isPredictableIntegral_and_unique h𝓕 hMsem hJ.1).2.2 J hJ).1
  have hKrc := hrc (hKsem K hK).1
  have hZrc := hrc hZsem
  have hIJ := IsLocalMartingale.add h𝓕 (isLocalMartingale_predictableIntegral h𝓕 hZ hI)
    (isLocalMartingale_predictableIntegral h𝓕 hM hJ) hIrc hJrc
  have hIJrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω + J t ω := by
    filter_upwards [hIrc, hJrc] with ω h1 h2 using h1.add h2
  have hCDrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ C t ω - D t ω := by
    filter_upwards [hD.isCadlag, hD.isCadlag_compensator] with ω h1 h2 using h1.isRightContinuous.sub h2.isRightContinuous
  have hL1 := IsLocalMartingale.add h𝓕 hIJ hD.isLocalMartingale hIJrc hCDrc
  have hL1rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω + J t ω + (C t ω - D t ω) := by
    filter_upwards [hIJrc, hCDrc] with ω h1 h2 using h1.add h2
  have hZ0 : IsLocalMartingale 𝓕 P fun t ω ↦ M 0 ω * (Z t ω - Z 0 ω) :=
    IsLocalMartingale.mul_initial (IsLocalMartingale.sub_initial hZ) (hM.stronglyAdapted 0).measurable
  have hZ0rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M 0 ω * (Z t ω - Z 0 ω) := by
    filter_upwards [hZrc] with ω h
    exact IsRightContinuous.const.mul (h.sub IsRightContinuous.const)
  have hL2 := IsLocalMartingale.add h𝓕 hZ0 (isLocalMartingale_predictableIntegral h𝓕 hZ hK) hZ0rc hKrc
  have hL2rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M 0 ω * (Z t ω - Z 0 ω) + K t ω := by
    filter_upwards [hZ0rc, hKrc] with ω h1 h2 using h1.add h2
  have hL := IsLocalMartingale.sub h𝓕 hL1 hL2 hL1rc hL2rc
  have hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦
      I t ω + J t ω + (C t ω - D t ω) - (M 0 ω * (Z t ω - Z 0 ω) + K t ω) := by
    filter_upwards [hL1rc, hL2rc] with ω h1 h2 using h1.sub h2
  refine IsLocalMartingale.congr_indistinguishable h𝓕 (isLocalMartingale_stoppedProcess h𝓕 hL hLrc hT) ?_
  filter_upwards [hle, hCeq, hparts K hK, hVint, hDv, hD.isCadlag_compensator, hD.zero] with ω h1 h2 h3 h4 h5 h6 h7 t
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, r = (min (t : WithTop ℝ≥0) (T ω)).untopA := ⟨_, rfl⟩
  have hrT : (r : WithTop ℝ≥0) ≤ T ω := by
    rw [hr, coe_untopA_min]
    exact min_le_right _ _
  simp only [stoppedProcess, ← hr]
  have hVeq (s : ℝ≥0) (h0 : 0 < s) (hs : s ≤ r) : V s ω = (leftLimProcess Z s ω)⁻¹ := by
    simp only [V]
    rw [max_eq_left (h1 s h0 ((WithTop.coe_le_coe.2 hs).trans hrT))]
  have hG : finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D r ω = finiteVariationIntegral V D r ω :=
    (pathIntegral_congr _ hVeq).symm
  have hone (s : ℝ≥0) (h0 : 0 < s) (hs : s ≤ r) : leftLimProcess Z s ω * V s ω = 1 := by
    rw [hVeq s h0 hs]
    exact mul_inv_cancel₀ (hc.trans_le (h1 s h0 ((WithTop.coe_le_coe.2 hs).trans hrT))).ne'
  have hint1 : IntegrableOn (fun s ↦ leftLimProcess Z s ω * V s ω) (Set.Ioc 0 r) (pathVariationMeasure fun s ↦ D s ω) :=
    (integrableOn_const (C := (1 : ℝ)) (pathVariationMeasure_Ioc_lt_top h5 h6.isRightContinuous r).ne).congr_fun
      (fun s hs ↦ (hone s hs.1 hs.2).symm) measurableSet_Ioc
  have hZG : finiteVariationIntegral (leftLimProcess Z) (finiteVariationIntegral V D) r ω = D r ω := by
    have e1 : finiteVariationIntegral (leftLimProcess Z) (finiteVariationIntegral V D) r ω =
        pathIntegral (fun s ↦ leftLimProcess Z s ω * V s ω) (fun s ↦ D s ω) r :=
      pathIntegral_pathIntegral h5 h6.isRightContinuous h4 hint1
    rw [e1, pathIntegral_congr _ hone, pathIntegral_one h5 h6.isRightContinuous, h7, sub_zero]
  have hG0 : finiteVariationIntegral V D 0 ω = 0 := pathIntegral_zero_time _ _
  have h3r := h3 r
  rw [hZG, hG0] at h3r
  rw [hG, h2 r]
  linear_combination h3r

end Compensated

/-! ### The theorem -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure Q] in
/-- Step for [kallenberg2021], Theorem 20.9: for a density process `Z`, there are optional times
`T k`, localizing for `Q`, with `Z_- ≥ 1 / (k + 1)` on `(0, T k]`, almost surely for `P`. They need
not be localizing for `P`. -/
theorem exists_isLocalizingSequence_le_leftLimProcess (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) : ∃ T : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 T Q ∧
      ∀ k, ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → (s : WithTop ℝ≥0) ≤ T k ω → 1 / ((k : ℝ) + 1) ≤ leftLimProcess Z s ω := by
  have hQP : Q ≪ P := absolutelyContinuous_of_isCompleteFor h𝓕 fun t _ A hA h ↦ ae_of_ae_of_mem hZ hA h
  obtain ⟨Z', hZ', hZ'cad, hZZ'⟩ :=
    exists_adapted_isCadlag_indistinguishable h𝓕 (fun t ↦ (hZ.stronglyAdapted t).measurable) hZ.isCadlag
  have hZ'prog := isStronglyProgressive_of_isRightContinuous (fun t ↦ (hZ' t).stronglyMeasurable)
    (fun ω ↦ (hZ'cad ω).isRightContinuous)
  let T : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ debut {p : ℝ≥0 × Ω | Z' p.1 p.2 < 1 / ((k : ℝ) + 1)}
  have hTlt (k : ℕ) (ω : Ω) (r : ℝ≥0) (hr : (r : WithTop ℝ≥0) < T k ω) : 1 / ((k : ℝ) + 1) ≤ Z' r ω := by
    by_contra h
    exact absurd hr (not_lt.2 (sInf_le ⟨r, not_le.1 h, rfl⟩))
  refine ⟨T, ⟨⟨fun k ↦ ?_, ?_⟩, .of_forall fun ω k l hkl ↦ ?_⟩, fun k ↦ ?_⟩
  · refine Kallenberg.Internal.Martingale.isStoppingTime_debut h𝓕 fun t ↦ ?_
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
        {p : Set.Iic t × Ω | Z' p.1 p.2 < 1 / ((k : ℝ) + 1)} :=
      measurableSet_lt (hZ'prog t).measurable measurable_const
    exact Measurable.indicator (f := fun _ : Set.Iic t × Ω ↦ (1 : ℝ)) measurable_const hset
  · filter_upwards [(ae_exists_pos_le_of_isDensityProcess h𝓕 hZ).1, hQP.ae_le hZZ'] with ω h1 h2
    refine WithTop.tendsto_nhds_top_iff _ |>.2 fun a ↦ ?_
    obtain ⟨c, hc, hca⟩ := h1 (a + 1)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
    filter_upwards [eventually_ge_atTop N] with k hk
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one a)) (le_sInf ?_)
    rintro _ ⟨r, hr, rfl⟩
    refine WithTop.coe_le_coe.2 (le_of_not_ge fun hra ↦ ?_)
    have h3 := (hca r hra).1
    rw [h2 r] at h3
    have h4 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div hk
    exact absurd (h3.trans_lt hr) (not_lt.2 (h4.trans hN.le))
  · refine sInf_le_sInf (Set.image_mono fun r hr ↦ ?_)
    have hr' : Z' r ω < 1 / ((l : ℝ) + 1) := hr
    exact hr'.trans_le (Nat.one_div_le_one_div hkl)
  · filter_upwards [hZZ'] with ω h1 s h0 hs
    have hZω : (fun r ↦ Z r ω) = fun r ↦ Z' r ω := funext h1
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
    have hlim := (hZ'cad ω).tendsto_nhdsLT_leftLim s
    simp only [leftLimProcess, hZω]
    refine ge_of_tendsto hlim (eventually_nhdsWithin_iff.2 (.of_forall fun r hr ↦ ?_))
    exact hTlt k ω r (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hr) hs)

/-- [kallenberg2021], Theorem 20.9 (van Schuppen, Wong): let `Z` be a density process of `Q` with
respect to `P`, and `M` a regular local martingale for `P` such that `C = [M, Z]`, computed for `P`,
has locally integrable variation. Then `C` has a compensator `D = ⟨M, Z⟩` for `P`, and for every
such `D` the process `M - Z_-⁻¹ · D` is a local martingale for `Q`, with regular paths almost surely
for `Q`. The integral is a Stieltjes integral, which exists almost surely for `Q`, by
`ae_exists_pos_le_of_isDensityProcess`. -/
theorem isLocalMartingale_sub_integral_of_isDensityProcess (h𝓕 : 𝓕.IsCompleteFor P) {Z M C : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω)
    (hC : IsOptionalCovariation 𝓕 P M Z C) (hint : HasLocallyIntegrableVariation 𝓕 P C) :
    (∃ D : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P C D) ∧ ∀ D : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P C D →
      IsLocalMartingale 𝓕 Q (fun t ω ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω) ∧
        ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω := by
  have hQP : Q ≪ P := absolutelyContinuous_of_isCompleteFor h𝓕 fun t _ A hA h ↦ ae_of_ae_of_mem hZ hA h
  have hZloc : IsLocalMartingale 𝓕 P Z :=
    isLocalMartingale_of_martingale (martingale_and_integral_eq_one_of_isDensityProcess hZ).1
  obtain ⟨hMsem, hZsem⟩ := isSemimartingale_of_isOptionalCovariation hC
  obtain ⟨hCad, hCcad, -, -⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsem hZsem).2.2 C hC
  refine ⟨(exists_isSignedCompensator_and_unique h𝓕).1 C hCad hCcad hint, fun D hD ↦ ?_⟩
  have hDv := hD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hDad := stronglyAdapted_of_isPredictableProcess h𝓕 hD.isPredictableProcess
  have hrc := hcad.mono fun ω h ↦ h.isRightContinuous
  let G : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D
  have hG0 (ω : Ω) : G 0 ω = 0 := pathIntegral_zero_time _ _
  -- regular paths for `Q`
  have hYcad : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M t ω - G t ω := by
    obtain ⟨V', hV', hVV'⟩ := (isLocallyBoundedPredictable_leftLimProcess h𝓕
      (fun t ↦ (hZ.stronglyAdapted t).measurable) hZ.isCadlag).isPredictableProcess
    filter_upwards [(ae_exists_pos_le_of_isDensityProcess h𝓕 hZ).2 D hD.isCadlag_compensator hDv, hQP.ae_le hVV',
      hQP.ae_le hDv, hQP.ae_le hD.isCadlag_compensator, hQP.ae_le hcad] with ω h1 h2 h3 h4 h5
    have hm : Measurable fun s ↦ (leftLimProcess Z s ω)⁻¹ := by
      rw [show (fun s ↦ (leftLimProcess Z s ω)⁻¹) = fun s ↦ (V' s ω)⁻¹ from funext fun s ↦ by rw [h2 s]]
      exact (measurable_section_of_isStronglyProgressive hV'.isStronglyProgressive ω).inv
    have hi (t : ℝ≥0) := integrableOn_of_lintegral_lt_top hm (h1 t)
    exact h5.sub (isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn
      (locallyBoundedVariationOn_pathIntegral h3 h4.isRightContinuous hi)
      (isRightContinuous_pathIntegral h3 h4.isRightContinuous hi))
  refine ⟨?_, hYcad⟩
  have hYst (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ) : StronglyAdapted 𝓕 (stoppedProcess (fun t ω ↦ M t ω - G t ω) τ) :=
    stronglyAdapted_stoppedProcess_sub_finiteVariationIntegral h𝓕 hM.stronglyAdapted hrc hZ.stronglyAdapted hZ.isCadlag hDad
      hD.isCadlag_compensator hDv hτ
  have hYad : StronglyAdapted 𝓕 fun t ω ↦ M t ω - G t ω := by
    have h := hYst (fun _ ↦ ⊤) ((isLocalizingSequence_const_top 𝓕 P).isStoppingTime 0)
    have he : stoppedProcess (fun t ω ↦ M t ω - G t ω) (fun _ ↦ ⊤) = fun t ω ↦ M t ω - G t ω := by
      funext t ω
      simp only [stoppedProcess, untopA_min_top]
    rwa [he] at h
  obtain ⟨T, hT, hTle⟩ := exists_isLocalizingSequence_le_leftLimProcess h𝓕 hZ
  refine isLocalMartingale_of_forall_stoppedProcess hYad (hYcad.mono fun ω h ↦ h.isRightContinuous) hYst hT fun k ↦ ?_
  have hWloc := isLocalMartingale_stoppedProcess_mul_sub_integral h𝓕 hZloc hZ.isCadlag hM hC hD
    (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)) (hT.isStoppingTime k) (hTle k)
  obtain ⟨σ, hσ, hmart⟩ := hWloc.exists_localizing
  have hσQ : IsLocalizingSequence 𝓕 σ Q := ⟨⟨hσ.isStoppingTime, hQP.ae_le hσ.tendsto_top⟩, hQP.ae_le hσ.mono⟩
  refine ⟨hYst _ (hT.isStoppingTime k), σ, hσQ, fun j ↦ ?_⟩
  have hρ : IsStoppingTime 𝓕 (T k ⊓ σ j) := (hT.isStoppingTime k).min (hσ.isStoppingTime j)
  have hsub : stoppedProcess (fun t ω ↦ M t ω - M 0 ω - G t ω) (T k ⊓ σ j) =
      fun t ω ↦ stoppedProcess (stoppedProcess (fun t ω ↦ M t ω - G t ω) (T k)) (σ j) t ω -
        stoppedProcess (fun t ω ↦ M t ω - G t ω) (T k) 0 ω := by
    funext t ω
    rw [stoppedProcess_stoppedProcess, stoppedProcess_zero_time, hG0, inf_comm]
    simp only [stoppedProcess]
    ring
  rw [← hsub]
  refine isLocalMartingale_of_mul_isDensityProcess hZ hρ ?_ (.of_forall fun ω ↦ by rw [hG0]; ring) ?_
  · have h0 (t : ℝ≥0) : StronglyMeasurable[𝓕 t] (M 0) := (hM.stronglyAdapted 0).mono (𝓕.mono zero_le)
    have he : stoppedProcess (fun t ω ↦ M t ω - M 0 ω - G t ω) (T k ⊓ σ j) =
        fun t ω ↦ stoppedProcess (fun t ω ↦ M t ω - G t ω) (T k ⊓ σ j) t ω - M 0 ω := by
      funext t ω
      simp only [stoppedProcess]
      ring
    rw [he]
    exact fun t ↦ (hYst _ hρ t).sub (h0 t)
  · have h := hmart j
    rw [stoppedProcess_stoppedProcess, inf_comm] at h
    simpa only [stoppedProcess_zero_time] using h

end Girsanov

end Kallenberg.Internal.Semimartingales
