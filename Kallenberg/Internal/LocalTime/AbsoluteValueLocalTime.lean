/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.TanakaLocalTimeProperties
public import Kallenberg.Internal.LocalTime.OccupationDensityFormula
public import Kallenberg.Internal.LocalTime.SemimartingaleIntegrands
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.StochasticCalculus.MartingaleIntegral

/-! # Auxiliary results: The local time of the absolute value

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaFormula`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus
open Kallenberg.Internal.BrownianCalculus (isContinuousSemimartingaleDecomposition_self
  isContinuousLocalMartingale_of_isSemimartingaleIntegral)

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- For a nondecreasing continuous path `l` with `l 0 = 0` whose measure is carried by `{x = 0}`,
the path integral of `Real.leftSign |x|` against `l` is `-l`. -/
private lemma pathIntegral_leftSign_abs_eq_neg {x l : ℝ≥0 → ℝ}
    (hlmono : Monotone l) (hlcont : Continuous l) (hl0 : l 0 = 0)
    (hcar : pathMeasure l {s | x s = 0}ᶜ = 0) (t : ℝ≥0) :
    pathIntegral (fun s ↦ Real.leftSign |x s|) l t = - l t := by
  have hlb : LocallyBoundedVariationOn l Set.univ := locallyBoundedVariationOn_of_monotone hlmono
  have hrc : IsRightContinuous l := hlcont.isRightContinuous
  rw [((pathIntegral_spec hlb hrc).2.2.2 hlmono).2]
  have hae0 : ∀ᵐ s ∂pathMeasure l, x s = 0 := by
    rw [ae_iff]
    simpa [Set.compl_ofPred, eq_comm] using hcar
  have hae : ∀ᵐ s ∂(pathMeasure l).restrict (Set.Ioc 0 t), Real.leftSign |x s| = -1 := by
    filter_upwards [ae_restrict_of_ae hae0] with s hs
    simp [Real.leftSign, hs]
  have hreal : (pathMeasure l).real (Set.Ioc 0 t) = l t - l 0 := by
    rw [Measure.real, (Kallenberg.Internal.Compensator.pathMeasure_spec hlmono hrc).1 0 t]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hlmono zero_le))
  rw [integral_congr_ae hae, setIntegral_const, hreal]
  simp [hl0]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Almost surely, the Stieltjes integral of the sign of `|M|` against a local time `L` carried by
`{M = 0}` is `-L`. -/
private lemma finiteVariationIntegral_leftSign_abs_eq_neg {M L : ℝ≥0 → Ω → ℝ}
    (hLmono : ∀ᵐ ω ∂P, Monotone fun t ↦ L t ω)
    (hLcont : ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω)
    (hL0 : ∀ᵐ ω ∂P, L 0 ω = 0)
    (hcar : ∀ᵐ ω ∂P, pathMeasure (fun t ↦ L t ω) {s | M s ω = 0}ᶜ = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral (fun s ω ↦ Real.leftSign |M s ω|) L t ω = - L t ω := by
  filter_upwards [hLmono, hLcont, hL0, hcar] with ω hm hc h0 hcarω
  intro t
  simp only [finiteVariationIntegral]
  exact pathIntegral_leftSign_abs_eq_neg hm hc h0 hcarω t

/-- If `J` is the integral of the left-continuous sign of a continuous local martingale `M` against
`M`, then `J` is its own stochastic integral against `J` with the sign of `|M|`. -/
private lemma isStochasticIntegral_leftSign_abs_of_localTimeIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {M J : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMstrong : StronglyAdapted 𝓕 M) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hJ : IsSemimartingaleIntegral 𝓕 P M (fun t ω ↦ Real.leftSign (M t ω - 0)) J) :
    IsStochasticIntegral 𝓕 P J (fun t ω ↦ Real.leftSign |M t ω|) J := by
  simp only [sub_zero] at hJ
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.leftSign (M t ω)
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.leftSign |M t ω|
  have hMsm : IsContinuousSemimartingale 𝓕 P M :=
    ⟨M, fun _ _ ↦ (0 : ℝ), isContinuousSemimartingaleDecomposition_self hM⟩
  have hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_self hM
  have hVprog : IsStronglyProgressive 𝓕 V :=
    isStronglyProgressive_comp_of_continuous hMstrong hMc (h := Real.leftSign) measurable_real_leftSign
  have hUprog : IsStronglyProgressive 𝓕 U :=
    isStronglyProgressive_comp_of_continuous hMstrong hMc (h := fun x ↦ Real.leftSign |x|)
      (measurable_real_leftSign.comp continuous_abs.measurable)
  have hVsm : IsSemimartingaleIntegrand 𝓕 P M V :=
    isSemimartingaleIntegrand_comp_of_continuous h𝓕 hMsm hMstrong hMc measurable_real_leftSign
      fun _ ↦ ⟨1, fun x _ ↦ (abs_real_leftSign x).le⟩
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQsm : IsSemimartingaleCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    ⟨M, fun _ _ ↦ (0 : ℝ), M, fun _ _ ↦ (0 : ℝ), hMdec, hMdec, hQ⟩
  have hpre := ae_forall_pathMeasure_preimage_eq_zero_of_volume_eq_zero h𝓕 hQsm
  have hJUV : IsSemimartingaleIntegral 𝓕 P M (fun t ω ↦ U t ω * V t ω) J := by
    refine IsSemimartingaleIntegral.congr_ae h𝓕 hMdec hJ ?_
    filter_upwards [hpre] with ω hω
    have hμ : integratorMeasure 𝓕 P M (fun _ _ ↦ (0 : ℝ)) ω =
        pathMeasure (fun t ↦ covariation 𝓕 P M M t ω) := by
      simp [integratorMeasure, pathVariationMeasure_const]
    rw [hμ]
    have hnot : ∀ᵐ s ∂pathMeasure (fun t ↦ covariation 𝓕 P M M t ω), M s ω ≠ 0 := by
      rw [ae_iff]
      have hset : {s : ℝ≥0 | ¬ M s ω ≠ 0} = {s | M s ω ∈ ({0} : Set ℝ)} := by
        ext s
        simp
      rw [hset]
      exact hω {0} Real.volume_singleton
    filter_upwards [hnot] with s hs
    have hU1 : U s ω = 1 := by
      change Real.leftSign |M s ω| = 1
      rw [Real.leftSign]
      simp [abs_pos.mpr hs]
    rw [hU1, one_mul]
  have hUVprog : IsStronglyProgressive 𝓕 (fun t ω ↦ U t ω * V t ω) := hUprog.mul hVprog
  have hUVfun : Measurable fun x : ℝ ↦ Real.leftSign |x| * Real.leftSign x :=
    (measurable_real_leftSign.comp continuous_abs.measurable).mul measurable_real_leftSign
  have hUVsm : IsSemimartingaleIntegrand 𝓕 P M (fun t ω ↦ U t ω * V t ω) :=
    isSemimartingaleIntegrand_comp_of_continuous h𝓕 hMsm hMstrong hMc hUVfun
      fun _ ↦ ⟨1, fun x _ ↦ by
        rw [abs_mul, abs_real_leftSign, abs_real_leftSign]
        norm_num⟩
  have hchain := isSemimartingaleIntegral_chain_rule h𝓕 hUprog hVsm hJ
  have hUJ : IsSemimartingaleIntegrand 𝓕 P J U := hchain.1.mpr hUVsm
  have hUJ_sm : IsSemimartingaleIntegral 𝓕 P J U J := (hchain.2 hUJ J).mpr hJUV
  have hJlm : IsContinuousLocalMartingale 𝓕 P J :=
    (isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hJ).1
  have hUb : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |U s ω| ≤ C :=
    .of_forall fun _ _ ↦ ⟨1, fun s _ ↦ by simp [U, abs_real_leftSign]⟩
  have hMUJ : IsMartingaleIntegrand 𝓕 P J U :=
    isMartingaleIntegrand_of_bounded h𝓕 hJlm hUprog hUb
  exact ((isSemimartingaleIntegral_special_cases h𝓕).1 J hJlm hMUJ).mp hUJ_sm

/-- The local time of `|M|` at `0` is twice that of `M` at `0`, for a continuous local martingale
`M` with continuous paths for every `ω`. -/
private lemma isSemimartingaleLocalTime_abs_of_continuous (h𝓕 : 𝓕.IsCompleteFor P)
    {M L : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMstrong : StronglyAdapted 𝓕 M) (hMc : ∀ ω, Continuous fun t ↦ M t ω)
    (hL : IsSemimartingaleLocalTime 𝓕 P M 0 L) :
    IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ |M t ω|) 0 fun t ω ↦ 2 * L t ω := by
  have hLkeep : IsSemimartingaleLocalTime 𝓕 P M 0 L := hL
  obtain ⟨J, hJ, hLind⟩ := hL
  simp only [sub_zero] at hJ hLind
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.leftSign |M t ω|
  have hMsm : IsContinuousSemimartingale 𝓕 P M :=
    ⟨M, fun _ _ ↦ (0 : ℝ), isContinuousSemimartingaleDecomposition_self hM⟩
  have hLgood := ae_monotone_continuous_pathMeasure_eq_zero_of_isSemimartingaleLocalTime h𝓕 hLkeep
  have hLmono : ∀ᵐ ω ∂P, Monotone fun t ↦ L t ω := hLgood.mono fun _ h ↦ h.1
  have hLcont : ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω := hLgood.mono fun _ h ↦ h.2.1
  have hLcar : ∀ᵐ ω ∂P, pathMeasure (fun t ↦ L t ω) {t | M t ω = (0 : ℝ)}ᶜ = 0 :=
    hLgood.mono fun _ h ↦ h.2.2
  have hLdata := (exists_isSemimartingaleLocalTime_and_unique h𝓕 hMsm (0 : ℝ)).2.2 L hLkeep
  have hLad : Adapted 𝓕 L := hLdata.1
  have hL0 : ∀ᵐ ω ∂P, L 0 ω = 0 := hLdata.2.mono fun _ h ↦ h.2
  have hJlm : IsContinuousLocalMartingale 𝓕 P J :=
    (isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 hM hJ).1
  have hUprog : IsStronglyProgressive 𝓕 U :=
    isStronglyProgressive_comp_of_continuous hMstrong hMc (h := fun x ↦ Real.leftSign |x|)
      (measurable_real_leftSign.comp continuous_abs.measurable)
  have hUb : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |U s ω| ≤ C :=
    .of_forall fun _ _ ↦ ⟨1, fun s _ ↦ by simp [U, abs_real_leftSign]⟩
  have hU2SI : IsStochasticIntegral 𝓕 P J U J :=
    isStochasticIntegral_leftSign_abs_of_localTimeIntegral h𝓕 hM hMstrong hMc
      (by simpa only [sub_zero] using hJ)
  have hξmeas : Measurable[𝓕 0] (fun ω ↦ |M 0 ω|) :=
    continuous_abs.measurable.comp ((hMstrong 0).measurable)
  have hIconst : IsStochasticIntegral 𝓕 P (fun _ ω ↦ |M 0 ω|) U (fun _ _ ↦ (0 : ℝ)) :=
    isStochasticIntegral_const_of_measurable h𝓕 hξmeas hUprog hUb
  have hlin := isStochasticIntegral_linear_integrator h𝓕 hIconst hU2SI (1 : ℝ) (1 : ℝ)
  have hMpart_ind : Indistinguishable P (fun t ω ↦ (1 : ℝ) * |M 0 ω| + 1 * J t ω)
      (fun t ω ↦ |M 0 ω| + J t ω) := by
    filter_upwards with ω t
    ring
  have hJ_ind : Indistinguishable P (fun t ω ↦ (1 : ℝ) * 0 + 1 * J t ω) J := by
    filter_upwards with ω t
    ring
  have hI' : IsStochasticIntegral 𝓕 P (fun t ω ↦ |M 0 ω| + J t ω) U J :=
    isStochasticIntegral_congr h𝓕 hlin hMpart_ind hJ_ind
  have hMpart_lm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ |M 0 ω| + J t ω) :=
    IsContinuousLocalMartingale.add h𝓕
      (isCovariation_const (P := P) (𝓕 := 𝓕) hξmeas).1 hJlm
  have hLvar : HasLocallyFiniteVariation P L :=
    hLmono.mono fun _ hm ↦ locallyBoundedVariationOn_of_monotone hm
  have hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ |M t ω|)
      (fun t ω ↦ |M 0 ω| + J t ω) L :=
    { adapted := fun t ↦ continuous_abs.measurable.comp ((hMstrong t).measurable)
      isContinuousLocalMartingale := hMpart_lm
      adapted_variation := hLad
      continuous_variation := hLcont
      zero_variation := hL0
      hasLocallyFiniteVariation := hLvar
      indistinguishable := by
        filter_upwards [hLind] with ω hω t
        rw [hω t]
        ring }
  have hAV : IsVariationIntegrand 𝓕 P L U :=
    isVariationIntegrand_of_bounded hLcont hLvar hUprog hUb
  have hFinVarU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral U L t ω = - L t ω :=
    finiteVariationIntegral_leftSign_abs_eq_neg hLmono hLcont hL0 hLcar
  have hIabs : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ |M t ω|) U
      (fun t ω ↦ J t ω - L t ω) := by
    refine (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hMdec hI' hAV ?_ (Y := fun t ω ↦ J t ω - L t ω)).mpr ?_
    · filter_upwards with ω
      exact ae_of_all _ fun s ↦ rfl
    · filter_upwards [hFinVarU] with ω hω t
      rw [hω t]
      ring
  have hLind_abs : Indistinguishable P (fun t ω ↦ 2 * L t ω)
      (fun t ω ↦ |(|M t ω| - 0)| - |(|M 0 ω| - 0)| - (J t ω - L t ω)) := by
    filter_upwards [hLind] with ω hω t
    rw [hω t]
    simp only [sub_zero, abs_abs]
    ring
  refine ⟨fun t ω ↦ J t ω - L t ω, ?_, hLind_abs⟩
  simpa only [sub_zero] using hIabs

/-- Check of `IsSemimartingaleLocalTime`, for the value of the sign at `0`: for a continuous local
martingale `M` with local time `L` at `0`, the local time of `|M|` at `0` is `2 L`. -/
theorem isSemimartingaleLocalTime_abs (h𝓕 : 𝓕.IsCompleteFor P) {M L : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hL : IsSemimartingaleLocalTime 𝓕 P M 0 L) :
    IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ |M t ω|) 0 fun t ω ↦ 2 * L t ω := by
  obtain ⟨M', hM'strong, hM'c, hMM'⟩ :=
    exists_continuous_indistinguishable h𝓕 hM.toIsLocalMartingale.stronglyAdapted hM.continuous
  have hM' : IsContinuousLocalMartingale 𝓕 P M' :=
    IsContinuousLocalMartingale.congr h𝓕 hM hMM'
  have hL' : IsSemimartingaleLocalTime 𝓕 P M' 0 L := by
    obtain ⟨J, hJ, hLind⟩ := hL
    simp only [sub_zero] at hJ hLind
    refine ⟨J, ?_, ?_⟩
    · have hJ1 : IsSemimartingaleIntegral 𝓕 P M (fun t ω ↦ Real.leftSign (M' t ω - 0)) J := by
        refine IsSemimartingaleIntegral.congr_integrand_ae_all hJ ?_
        filter_upwards [hMM'] with ω hω s
        rw [hω s, sub_zero]
      exact IsSemimartingaleIntegral.congr h𝓕 hJ1 hMM' (Indistinguishable.refl P J)
    · filter_upwards [hLind, hMM'] with ω hω hMω t
      rw [hω t]
      simp only [hMω t, hMω 0, sub_zero]
  have hAbs' : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ |M' t ω|) 0 fun t ω ↦ 2 * L t ω :=
    isSemimartingaleLocalTime_abs_of_continuous h𝓕 hM' hM'strong hM'c hL'
  obtain ⟨I, hI, hLindAbs⟩ := hAbs'
  have hMabs_ind : Indistinguishable P (fun t ω ↦ |M' t ω|) (fun t ω ↦ |M t ω|) := by
    filter_upwards [hMM'] with ω hω t
    rw [hω t]
  have hI1 : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ |M t ω|)
      (fun t ω ↦ Real.leftSign (|M' t ω| - 0)) I :=
    IsSemimartingaleIntegral.congr h𝓕 hI hMabs_ind (Indistinguishable.refl P I)
  have hI2 : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ |M t ω|)
      (fun t ω ↦ Real.leftSign (|M t ω| - 0)) I := by
    refine IsSemimartingaleIntegral.congr_integrand_ae_all hI1 ?_
    filter_upwards [hMM'] with ω hω s
    simp only [sub_zero]
    rw [← hω s]
  have hLindM : Indistinguishable P (fun t ω ↦ 2 * L t ω)
      (fun t ω ↦ |(|M t ω| - 0)| - |(|M 0 ω| - 0)| - I t ω) := by
    filter_upwards [hLindAbs, hMM'] with ω hω hMω t
    rw [hω t, hMω t, hMω 0]
  exact ⟨I, hI2, hLindM⟩

end Stochastic

end Kallenberg.Internal.LocalTime
