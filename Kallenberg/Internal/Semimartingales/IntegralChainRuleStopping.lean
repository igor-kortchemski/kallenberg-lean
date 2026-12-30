/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.IntegralBracketJumpIdentities
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.StoppedCovariation
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.StoppedPaths

/-! # Chain rule and stopping for the integral

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Chain rule for `L(M)` -/

section ChainRule

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- For `V` in `L(M)` and a version `Q` of `[M]`, almost surely at all times together,
`U² · (V² · Q) = (U V)² · Q` in terms of increasing integrals. -/
private lemma ae_increasingIntegral_chain_eq (h𝓕 : 𝓕.IsCompleteFor P) {M U V J : ℝ≥0 → Ω → ℝ}
    (hU : IsPredictableProcess 𝓕 P U) (hJ : IsLocalMartingaleIntegral 𝓕 P M V J)
    {Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2)
        (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) t ω =
      increasingIntegral (fun s ω ↦ ‖U s ω * V s ω‖ₑ ^ 2) Q t ω := by
  have hVfin : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ :=
    (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hJ.integrator hQ V).2.2
      hJ.integrand
  have hVmeas : ∀ᵐ ω ∂P, Measurable fun s : ℝ≥0 ↦ V s ω :=
    ae_measurable_path_of_isPredictableProcess hJ.integrand.isPredictableProcess
  have hUmeas : ∀ᵐ ω ∂P, Measurable fun s : ℝ≥0 ↦ U s ω :=
    ae_measurable_path_of_isPredictableProcess hU
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hQcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Q t ω :=
    ae_isCadlag_of_isOptionalCovariation h𝓕 hQ
  have hFV : ∀ᵐ ω ∂P, ∀ t,
      ENNReal.ofReal (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q t ω) =
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω :=
    ae_ofReal_finiteVariationIntegral_eq_increasingIntegral h𝓕 hJ hQ
  filter_upwards [hVfin, hVmeas, hUmeas, hQmono, hQcad, hFV] with ω hVfinω hVmeasω hUmeasω hQmonoω
    hQcadω hFVω
  intro t
  let q : ℝ≥0 → ℝ := fun s ↦ Q s ω
  let u : ℝ≥0 → ℝ := fun s ↦ U s ω
  let v : ℝ≥0 → ℝ := fun s ↦ V s ω
  have hFVint : ∀ s : ℝ≥0, finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q s ω =
      ∫ r in Set.Ioc 0 s, V r ω ^ 2 ∂pathMeasure q := by
    intro s
    have hx : LocallyBoundedVariationOn q Set.univ := locallyBoundedVariationOn_of_monotone hQmonoω
    have hspec := (pathIntegral_spec hx hQcadω.isRightContinuous).2.2.2 hQmonoω
    exact hspec.2 (fun r ↦ V r ω ^ 2) s
  have hRto : (fun s : ℝ≥0 ↦ finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q s ω) =
      fun s ↦ (∫⁻ r in Set.Ioc 0 s, ‖v r‖ₑ ^ 2 ∂pathMeasure q).toReal := by
    funext s
    have hnonneg : 0 ≤ finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q s ω := by
      rw [hFVint s]
      exact setIntegral_nonneg measurableSet_Ioc fun r _ ↦ sq_nonneg (V r ω)
    have hs : ENNReal.ofReal (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q s ω) =
        ∫⁻ r in Set.Ioc 0 s, ‖v r‖ₑ ^ 2 ∂pathMeasure q := by
      simpa only [q, v, increasingIntegral] using hFVω s
    calc
      finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q s ω =
          (ENNReal.ofReal (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q s ω)).toReal := by
            rw [ENNReal.toReal_ofReal hnonneg]
      _ = (∫⁻ r in Set.Ioc 0 s, ‖v r‖ₑ ^ 2 ∂pathMeasure q).toReal := by rw [hs]
  have hsq := lintegral_sq_pathMeasure_toReal_lintegral_sq (q := q) (u := u) (v := v)
    hQmonoω hQcadω.isRightContinuous hUmeasω hVmeasω
    (fun s ↦ by simpa only [q, v, increasingIntegral] using hVfinω s) t
  calc
    increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2)
        (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) t ω =
        ∫⁻ s in Set.Ioc 0 t, ‖u s‖ₑ ^ 2
          ∂pathMeasure (fun s ↦ (∫⁻ r in Set.Ioc 0 s, ‖v r‖ₑ ^ 2 ∂pathMeasure q).toReal) := by
            simp only [increasingIntegral]
            rw [hRto]
    _ = ∫⁻ s in Set.Ioc 0 t, ‖u s * v s‖ₑ ^ 2 ∂pathMeasure q := hsq
    _ = increasingIntegral (fun s ω ↦ ‖U s ω * V s ω‖ₑ ^ 2) Q t ω := rfl

/-- For `V` in `L(M)` and `C = [M, N]`, almost surely
`U · (V · C) = (U V) · C`. -/
private lemma ae_finiteVariationIntegral_assoc_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P)
    {M N U V C : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V)
    (hUV : IsPredictableMartingaleIntegrand 𝓕 P M fun t ω ↦ U t ω * V t ω)
    (hC : IsOptionalCovariation 𝓕 P M N C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral U (finiteVariationIntegral V C) t ω =
        finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) C t ω := by
  obtain ⟨hMsemi, hNsemi⟩ := isSemimartingale_of_isOptionalCovariation hC
  have hCgood := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hNsemi).2.2 C hC
  have hCvar : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ := hCgood.2.2.2
  have hCcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω := hCgood.2.1
  have hVint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ :=
    ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hM hV hC
  have hUVint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖U s ω * V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ :=
    ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hM hUV hC
  have hVmeas : ∀ᵐ ω ∂P, Measurable fun s : ℝ≥0 ↦ V s ω :=
    ae_measurable_path_of_isPredictableProcess hV.isPredictableProcess
  have hUVmeas : ∀ᵐ ω ∂P, Measurable fun s : ℝ≥0 ↦ U s ω * V s ω :=
    ae_measurable_path_of_isPredictableProcess hUV.isPredictableProcess
  filter_upwards [hCvar, hCcad, hVint, hUVint, hVmeas, hUVmeas] with ω hCvarω hCcadω hVintω hUVintω
    hVmeasω hUVmeasω
  intro t
  have hv : ∀ s : ℝ≥0, IntegrableOn (fun r ↦ V r ω) (Set.Ioc 0 s)
      (pathVariationMeasure (fun r ↦ C r ω)) := fun s ↦
    integrableOn_of_lintegral_lt_top hVmeasω (hVintω s)
  have huv : IntegrableOn (fun r ↦ U r ω * V r ω) (Set.Ioc 0 t)
      (pathVariationMeasure (fun r ↦ C r ω)) :=
    integrableOn_of_lintegral_lt_top hUVmeasω (hUVintω t)
  exact pathIntegral_pathIntegral hCvarω hCcadω.isRightContinuous hv huv

/-- [kallenberg2021], Theorem 20.13 (ii), property (iii) of Theorem 20.2: `U · (V · M) = (U V) · M`.
For `V` in `L(M)`, `J = V · M` and `U` predictable, `U` is in `L(J)` iff `U V` is in `L(M)`, and
then the two integrals have the same versions. -/
theorem isLocalMartingaleIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {M U V J : ℝ≥0 → Ω → ℝ}
    (hU : IsPredictableProcess 𝓕 P U) (hJ : IsLocalMartingaleIntegral 𝓕 P M V J) :
    (IsPredictableMartingaleIntegrand 𝓕 P J U ↔ IsPredictableMartingaleIntegrand 𝓕 P M fun t ω ↦ U t ω * V t ω) ∧
      ∀ K : ℝ≥0 → Ω → ℝ,
        IsLocalMartingaleIntegral 𝓕 P J U K ↔ IsLocalMartingaleIntegral 𝓕 P M (fun t ω ↦ U t ω * V t ω) K := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ U t ω * V t ω
  have hUVpred : IsPredictableProcess 𝓕 P W :=
    isPredictableProcess_mul hU hJ.integrand.isPredictableProcess
  obtain ⟨Q, hQ, τ, hτ, hfin⟩ := hJ.integrand.exists_localizing
  let R : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q
  have hR : IsOptionalCovariation 𝓕 P J J R :=
    isOptionalCovariation_localMartingaleIntegral_self h𝓕 hJ hQ
  have hEq := ae_increasingIntegral_chain_eq h𝓕 hU hJ hQ
  have hint_iff : IsPredictableMartingaleIntegrand 𝓕 P J U ↔
      IsPredictableMartingaleIntegrand 𝓕 P M W := by
    have hcharJ := (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable
      h𝓕 hJ.isLocalMartingale hR U).1
    have hcharM := (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable
      h𝓕 hJ.integrator hQ W).1
    have hEqSup : ∀ σ : ℕ → Ω → WithTop ℝ≥0, ∀ n : ℕ,
        (fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ σ n ω),
          increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) R t ω ^ (1 / 2 : ℝ)) =ᵐ[P]
        fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ σ n ω),
          increasingIntegral (fun s ω ↦ ‖W s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) := by
      intro σ n
      filter_upwards [hEq] with ω hω
      refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
      rw [hω t]
    constructor
    · intro h
      obtain ⟨-, σ, hσ, hf⟩ := hcharJ.mp h
      refine hcharM.mpr ⟨hUVpred, σ, hσ, fun n ↦ ?_⟩
      rw [← lintegral_congr_ae (hEqSup σ n)]
      exact hf n
    · intro h
      obtain ⟨-, σ, hσ, hf⟩ := hcharM.mp h
      refine hcharJ.mpr ⟨hU, σ, hσ, fun n ↦ ?_⟩
      rw [lintegral_congr_ae (hEqSup σ n)]
      exact hf n
  refine ⟨hint_iff, fun K ↦ ⟨?_, ?_⟩⟩
  · intro hKJ
    have hUV : IsPredictableMartingaleIntegrand 𝓕 P M W := hint_iff.mp hKJ.integrand
    refine
      { integrator := hJ.integrator
        isCadlag_integrator := hJ.isCadlag_integrator
        integrand := hUV
        isLocalMartingale := hKJ.isLocalMartingale
        isCadlag := hKJ.isCadlag
        zero := hKJ.zero
        isOptionalCovariation := ?_ }
    intro N C hN hNcad hC
    have hJC : IsOptionalCovariation 𝓕 P J N (finiteVariationIntegral V C) :=
      hJ.isOptionalCovariation N C hN hNcad hC
    have hKJC : IsOptionalCovariation 𝓕 P K N
        (finiteVariationIntegral U (finiteVariationIntegral V C)) :=
      hKJ.isOptionalCovariation N (finiteVariationIntegral V C) hN hNcad hJC
    have hassoc := ae_finiteVariationIntegral_assoc_of_isOptionalCovariation h𝓕 hJ.integrator
      hJ.integrand hUV hC
    exact IsOptionalCovariation.congr h𝓕 hKJC (.refl P K) (.refl P N) hassoc
  · intro hKM
    have hUint : IsPredictableMartingaleIntegrand 𝓕 P J U := hint_iff.mpr hKM.integrand
    refine
      { integrator := hJ.isLocalMartingale
        isCadlag_integrator := hJ.isCadlag
        integrand := hUint
        isLocalMartingale := hKM.isLocalMartingale
        isCadlag := hKM.isCadlag
        zero := hKM.zero
        isOptionalCovariation := ?_ }
    intro N C' hN hNcad hC'
    have hMsemi : IsSemimartingale 𝓕 P M :=
      (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hJ.integrator hJ.isCadlag_integrator
    have hNsemi : IsSemimartingale 𝓕 P N := (isSemimartingale_of_isOptionalCovariation hC').2
    obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hNsemi).1
    have hJsemi : IsSemimartingale 𝓕 P J :=
      (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 J hJ.isLocalMartingale hJ.isCadlag
    have hJC : IsOptionalCovariation 𝓕 P J N (finiteVariationIntegral V C) :=
      hJ.isOptionalCovariation N C hN hNcad hC
    have hC'ind : Indistinguishable P C' (finiteVariationIntegral V C) :=
      (exists_isOptionalCovariation_and_unique h𝓕 hJsemi hNsemi).2.1 C' _ hC' hJC
    have hFCind : Indistinguishable P (finiteVariationIntegral U C')
        (finiteVariationIntegral U (finiteVariationIntegral V C)) :=
      finiteVariationIntegral_congr_of_indistinguishable hC'ind
    have hKM_cov : IsOptionalCovariation 𝓕 P K N (finiteVariationIntegral W C) :=
      hKM.isOptionalCovariation N C hN hNcad hC
    have hassoc := ae_finiteVariationIntegral_assoc_of_isOptionalCovariation h𝓕 hJ.integrator
      hJ.integrand hKM.integrand hC
    exact IsOptionalCovariation.congr h𝓕 hKM_cov (.refl P K) (.refl P N)
      (hFCind.trans hassoc).symm

end ChainRule

/-! ### Stopping an integral -/

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 20.13 (ii), property (v) of Theorem 20.2:
`(V · M)^τ = V · M^τ = (V 1_{[0, τ]}) · M` for every optional time `τ`. -/
theorem isLocalMartingaleIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalMartingaleIntegral 𝓕 P (stoppedProcess M τ) V (stoppedProcess I τ) ∧
      IsLocalMartingaleIntegral 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess I τ) := by
  obtain ⟨Q, hQ, σ, hσ, hfin⟩ := hI.integrand.exists_localizing
  have hMstopped : IsLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isLocalMartingale_stoppedProcess h𝓕 hI.integrator
      (hI.isCadlag_integrator.mono fun ω h => h.isRightContinuous) hτ
  have hMstopped_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ stoppedProcess M τ t ω :=
    hI.isCadlag_integrator.mono fun ω h => isCadlag_stoppedProcess h τ
  have hIstopped_lm : IsLocalMartingale 𝓕 P (stoppedProcess I τ) :=
    isLocalMartingale_stoppedProcess h𝓕 hI.isLocalMartingale
      (hI.isCadlag.mono fun ω h => h.isRightContinuous) hτ
  have hIstopped_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ stoppedProcess I τ t ω :=
    hI.isCadlag.mono fun ω h => isCadlag_stoppedProcess h τ
  have hIstopped_zero : ∀ᵐ ω ∂P, stoppedProcess I τ 0 ω = 0 := by
    filter_upwards [hI.zero] with ω h0
    simpa only [stoppedProcess_zero_time] using h0
  refine ⟨?_, ?_⟩
  · let R : ℝ≥0 → Ω → ℝ := stoppedProcess Q τ
    have hR : IsOptionalCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ) R :=
      (isOptionalCovariation_stoppedProcess h𝓕 hQ hτ).2
    have hVstopped : IsPredictableMartingaleIntegrand 𝓕 P (stoppedProcess M τ) V := by
      refine (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable
        h𝓕 hMstopped hR V).1.mpr ⟨hI.integrand.isPredictableProcess, σ, hσ, fun n ↦ ?_⟩
      have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
        ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
      have hQcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Q t ω :=
        ae_isCadlag_of_isOptionalCovariation h𝓕 hQ
      have hle : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) R t ω ≤
            increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
        filter_upwards [hQmono, hQcad] with ω hmono hcad
        intro t
        have hμle : pathMeasure (fun s ↦ stoppedProcess Q τ s ω) ≤
            pathMeasure (fun s ↦ Q s ω) :=
          pathMeasure_stoppedProcess_le hmono hcad.isRightContinuous τ
        simp only [increasingIntegral]
        exact lintegral_mono' (Measure.restrict_mono (le_refl (Set.Ioc 0 t)) hμle) le_rfl
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hfin n)
      filter_upwards [hle] with ω hω
      refine iSup_le fun t => iSup_le fun ht => ?_
      refine (ENNReal.rpow_le_rpow (hω t) (by norm_num)).trans ?_
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    refine
      { integrator := hMstopped
        isCadlag_integrator := hMstopped_cad
        integrand := hVstopped
        isLocalMartingale := hIstopped_lm
        isCadlag := hIstopped_cad
        zero := hIstopped_zero
        isOptionalCovariation := ?_ }
    intro N C hN hNcad hC
    have hMsemi : IsSemimartingale 𝓕 P M :=
      (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hI.integrator hI.isCadlag_integrator
    have hMτsemi : IsSemimartingale 𝓕 P (stoppedProcess M τ) :=
      (isSemimartingale_of_isOptionalCovariation hC).1
    have hNsemi : IsSemimartingale 𝓕 P N := (isSemimartingale_of_isOptionalCovariation hC).2
    obtain ⟨C0, hC0⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hNsemi).1
    have hC0good := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hNsemi).2.2 C0 hC0
    have hC0var : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ C0 t ω) Set.univ := hC0good.2.2.2
    have hC0cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ C0 t ω := hC0good.2.1
    have hC0stop : IsOptionalCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess C0 τ) :=
      (isOptionalCovariation_stoppedProcess h𝓕 hC0 hτ).1
    have hCind : Indistinguishable P C (stoppedProcess C0 τ) :=
      (exists_isOptionalCovariation_and_unique h𝓕 hMτsemi hNsemi).2.1 C (stoppedProcess C0 τ) hC hC0stop
    have hIcov : IsOptionalCovariation 𝓕 P I N (finiteVariationIntegral V C0) :=
      hI.isOptionalCovariation N C0 hN hNcad hC0
    have hIstop : IsOptionalCovariation 𝓕 P (stoppedProcess I τ) N
        (stoppedProcess (finiteVariationIntegral V C0) τ) :=
      (isOptionalCovariation_stoppedProcess h𝓕 hIcov hτ).1
    have hFVcongr : Indistinguishable P (finiteVariationIntegral V C)
        (finiteVariationIntegral V (stoppedProcess C0 τ)) :=
      finiteVariationIntegral_congr_of_indistinguishable hCind
    have hFVstop : Indistinguishable P (finiteVariationIntegral V (stoppedProcess C0 τ))
        (stoppedProcess (finiteVariationIntegral V C0) τ) := by
      filter_upwards [hC0var, hC0cad] with ω hvar hcad t
      exact finiteVariationIntegral_stoppedProcess hvar hcad.isRightContinuous V τ t
    exact IsOptionalCovariation.congr h𝓕 hIstop (.refl P _) (.refl P N) (hFVcongr.trans hFVstop).symm
  · let W : ℝ≥0 → Ω → ℝ := fun t ω => {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω
    have hWpred : IsPredictableProcess 𝓕 P W :=
      isPredictableProcess_indicator_le_time hI.integrand.isPredictableProcess hτ
    have hWintegrand : IsPredictableMartingaleIntegrand 𝓕 P M W := by
      refine (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable
        h𝓕 hI.integrator hQ W).1.mpr ⟨hWpred, σ, hσ, fun n ↦ ?_⟩
      have hle : ∀ (ω : Ω) (t : ℝ≥0),
          increasingIntegral (fun s ω ↦ ‖W s ω‖ₑ ^ 2) Q t ω ≤
            increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
        intro ω t
        refine lintegral_mono (fun s => ?_)
        have hWle : ‖W s ω‖ₑ ≤ ‖V s ω‖ₑ := by
          simp only [W]
          by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
          · rw [Set.indicator_of_mem (show ω ∈ {ω : Ω | (s : WithTop ℝ≥0) ≤ τ ω} from hs)]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω : Ω | (s : WithTop ℝ≥0) ≤ τ ω} from hs)]
            simp
        dsimp only
        exact pow_le_pow_left₀ (zero_le) hWle 2
      refine lt_of_le_of_lt (lintegral_mono ?_) (hfin n)
      intro ω
      refine iSup_le fun t => iSup_le fun ht => ?_
      refine (ENNReal.rpow_le_rpow (hle ω t) (by norm_num)).trans ?_
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    refine
      { integrator := hI.integrator
        isCadlag_integrator := hI.isCadlag_integrator
        integrand := hWintegrand
        isLocalMartingale := hIstopped_lm
        isCadlag := hIstopped_cad
        zero := hIstopped_zero
        isOptionalCovariation := ?_ }
    intro N C hN hNcad hC
    have hIC : IsOptionalCovariation 𝓕 P I N (finiteVariationIntegral V C) :=
      hI.isOptionalCovariation N C hN hNcad hC
    have hIstop : IsOptionalCovariation 𝓕 P (stoppedProcess I τ) N
        (stoppedProcess (finiteVariationIntegral V C) τ) :=
      (isOptionalCovariation_stoppedProcess h𝓕 hIC hτ).1
    have hFVeq : Indistinguishable P (finiteVariationIntegral W C)
        (stoppedProcess (finiteVariationIntegral V C) τ) :=
      Filter.Eventually.of_forall fun ω t => finiteVariationIntegral_indicator_le_time V C τ t ω
    exact IsOptionalCovariation.congr h𝓕 hIstop (.refl P _) (.refl P N) hFVeq.symm

end Stopping

end Kallenberg.Internal.Semimartingales
