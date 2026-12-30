/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
public import Kallenberg.Internal.BrownianCalculus.InverseDensityIntegrability
public import Kallenberg.Internal.BrownianCalculus.LocalMartingaleChangeMeasure
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.Internal.Semimartingales.PredictableIntegralMeasurability
public import Kallenberg.Internal.Semimartingales.DensityProcessChecks

/-! # Auxiliary results: transformation of the drift

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### Stieltjes integrals and stopping -/

section Paths

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A continuous function is integrable on `(0, t]` for the variation measure of a path. -/
theorem integrableOn_pathVariationMeasure_of_continuous {v : ℝ≥0 → ℝ} (hv : Continuous v) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) := by
  have := isLocallyFiniteMeasure_pathVariationMeasure x
  exact (hv.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

/-- `V · C^τ = (V · C)^τ` for the Stieltjes integral of a path of locally finite variation, for each
`ω`. No integrability is needed. -/
theorem finiteVariationIntegral_stoppedProcess_eq (V : ℝ≥0 → Ω → ℝ) {C : ℝ≥0 → Ω → ℝ} (τ : Ω → WithTop ℝ≥0) {ω : Ω}
    (hv : LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) (hrc : IsRightContinuous fun t ↦ C t ω) (t : ℝ≥0) :
    finiteVariationIntegral V (stoppedProcess C τ) t ω = stoppedProcess (finiteVariationIntegral V C) τ t ω := by
  simp only [finiteVariationIntegral, stoppedProcess]
  cases τ ω with
  | top => simp only [untopA_min_top]
  | coe c =>
    simp only [untopA_min_coe]
    exact pathIntegral_stop hv hrc _ c t

/-- The process `M - Z⁻¹ · C` is adapted, for every `ω` and with no integrability, if `M` and `Z`
are adapted, `Z` is continuous, and `C` is adapted with continuous paths of locally finite
variation. No completeness is needed. -/
theorem stronglyAdapted_girsanovTransform {M Z C : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted 𝓕 M) (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hC : StronglyAdapted 𝓕 C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hCv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) : StronglyAdapted 𝓕 (girsanovTransform M Z C) := by
  have hV : IsStronglyProgressive 𝓕 fun s ω ↦ (Z s ω)⁻¹ := fun t ↦
    ((hZ.isStronglyProgressive_of_continuous hZc) t).measurable.inv.stronglyMeasurable
  have h := Kallenberg.Internal.Semimartingales.adapted_finiteVariationIntegral_of_isCadlag (fun t ↦ (hC t).measurable)
    (fun ω ↦ (hCc ω).isRightContinuous) hCv hV
  exact fun t ↦ (hM t).sub (h t).stronglyMeasurable

/-- Stopping commutes with the transformation of the drift: `M̃^τ = M^τ - Z⁻¹ · C^τ`. -/
theorem stoppedProcess_girsanovTransform (M Z : ℝ≥0 → Ω → ℝ) {C : ℝ≥0 → Ω → ℝ} (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hCv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (girsanovTransform M Z C) τ = girsanovTransform (stoppedProcess M τ) Z (stoppedProcess C τ) := by
  funext t ω
  rw [girsanovTransform, finiteVariationIntegral_stoppedProcess_eq _ τ (hCv ω) (hCc ω).isRightContinuous]
  rfl

end Paths

/-! ### The product with the density, for a complete filtration -/

section Product

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], proof of Theorem 19.20, integration by parts: let `C = [M, Z]`, and let `V` be
a continuous adapted process with `V Z = 1` on `(0, τ]`. Then `(M - V · C)^τ Z` is a local
martingale. -/
theorem isLocalMartingale_stoppedProcess_sub_mul (h𝓕 : 𝓕.IsCompleteFor P) {M Z C V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hZ : IsContinuousLocalMartingale 𝓕 P Z) (hC : IsCovariation 𝓕 P M Z C)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hCv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) (hV : StronglyAdapted 𝓕 V)
    (hVc : ∀ ω, Continuous fun t ↦ V t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hVZ : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → Z s ω * V s ω = 1) :
    IsLocalMartingale 𝓕 P fun t ω ↦
      stoppedProcess (fun t ω ↦ M t ω - finiteVariationIntegral V C t ω) τ t ω * Z t ω := by
  have hCad := stronglyAdapted_of_isCovariation hM.stronglyAdapted hZ.stronglyAdapted hC
  -- the stopped covariation and its integral
  let D : ℝ≥0 → Ω → ℝ := stoppedProcess C τ
  have hDad : StronglyAdapted 𝓕 D := hCad.stoppedProcess hCc hτ
  have hDc (ω : Ω) : Continuous fun t ↦ D t ω := continuous_stoppedProcess (hCc ω) τ
  have hDv (ω : Ω) : LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ := locallyBoundedVariationOn_stoppedProcess (hCv ω) τ
  let A : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V D
  have hAad : Adapted 𝓕 A := Kallenberg.Internal.Semimartingales.adapted_finiteVariationIntegral_of_isCadlag
    (fun t ↦ (hDad t).measurable) (fun ω ↦ (hDc ω).isRightContinuous) hDv (hV.isStronglyProgressive_of_continuous hVc)
  have hVi (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ D s ω) :=
    integrableOn_pathVariationMeasure_of_continuous (hVc ω) _ t
  have hAc (ω : Ω) : Continuous fun t ↦ A t ω := continuous_pathIntegral (hDv ω) (hDc ω) (hVi ω)
  have hAv (ω : Ω) : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ :=
    locallyBoundedVariationOn_pathIntegral (hDv ω) (hDc ω).isRightContinuous (hVi ω)
  have hA0 (ω : Ω) : A 0 ω = 0 := pathIntegral_zero_time _ _
  -- decompositions
  have h0 : IsContinuousLocalMartingale 𝓕 P fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
    ⟨isLocalMartingale_of_martingale (martingale_zero _ _ _), .of_forall fun _ ↦ continuous_const⟩
  have hAdec : IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A :=
    ⟨hAad, h0, hAad, .of_forall hAc, .of_forall hA0, .of_forall hAv, .of_forall fun ω t ↦ (zero_add _).symm⟩
  have hZdec : IsContinuousSemimartingaleDecomposition 𝓕 P Z Z (fun _ _ ↦ 0) :=
    ⟨fun t ↦ (hZ.stronglyAdapted t).measurable, hZ, fun _ ↦ measurable_const, .of_forall fun _ ↦ continuous_const,
      .of_forall fun _ ↦ rfl, .of_forall fun _ ↦ locallyBoundedVariationOn_zero, .of_forall fun ω t ↦ (add_zero _).symm⟩
  have hcov : IsSemimartingaleCovariation 𝓕 P A Z (fun _ _ ↦ 0) := by
    refine ⟨_, _, _, _, hAdec, hZdec, .of_forall fun _ ↦ continuous_const, .of_forall fun _ ↦ rfl,
      .of_forall fun _ ↦ locallyBoundedVariationOn_zero, ?_⟩
    simpa only [zero_mul, sub_zero] using h0.toIsLocalMartingale
  -- the two integrals
  have hAZ : IsMartingaleIntegrand 𝓕 P Z A := by
    obtain ⟨Q, hQ⟩ := exists_isCovariation h𝓕 hZ hZ
    exact ((isSemimartingaleIntegrand_iff h𝓕 hZdec hQ.1 (hAad.stronglyAdapted.isStronglyProgressive_of_continuous hAc)).1.1
      ((exists_isSemimartingaleIntegral_of_continuous h𝓕 ⟨_, _, hZdec⟩ hAad).1 hAc)).1
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hZ hAZ
  have hI' := ((isSemimartingaleIntegral_special_cases h𝓕 (V := A) (Y := I)).1 Z hZ hAZ).2 hI
  have hZA : IsVariationIntegrand 𝓕 P A Z :=
    ⟨hZ.stronglyAdapted.isStronglyProgressive_of_continuous hZc, .of_forall fun ω t ↦
      (integrableOn_pathVariationMeasure_of_continuous (hZc ω) (fun s ↦ A s ω) t).2⟩
  have hJ := ((isSemimartingaleIntegral_special_cases h𝓕 (V := Z) (Y := finiteVariationIntegral Z A)).2 A hAdec hZA).2
    (.of_forall fun _ _ ↦ rfl)
  have hJeq (ω : Ω) (t : ℝ≥0) : finiteVariationIntegral Z A t ω = D t ω - C 0 ω := by
    have h1 : finiteVariationIntegral Z A t ω = finiteVariationIntegral (fun s ω ↦ Z s ω * V s ω) D t ω :=
      pathIntegral_pathIntegral (hDv ω) (hDc ω).isRightContinuous (hVi ω)
        (integrableOn_pathVariationMeasure_of_continuous ((hZc ω).mul (hVc ω)) _ t)
    rw [h1, finiteVariationIntegral_stoppedProcess_eq _ τ (hCv ω) (hCc ω).isRightContinuous]
    change pathIntegral (fun s ↦ Z s ω * V s ω) (fun s ↦ C s ω) (min (t : WithTop ℝ≥0) (τ ω)).untopA = _
    rw [pathIntegral_congr (w := fun _ ↦ 1) _ fun s hs0 hs ↦ hVZ ω s hs0 ?_,
      (pathIntegral_spec (hCv ω) (hCc ω).isRightContinuous).2.1]
    · rfl
    · refine (WithTop.coe_le_coe.2 hs).trans ?_
      rw [coe_untopA_min]
      exact min_le_right _ _
  -- the product
  have hMZ := (isCovariation_stoppedProcess h𝓕 hM hZ hC hτ).1.isLocalMartingale
  have hMc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ stoppedProcess M τ t ω * Z t ω - stoppedProcess C τ t ω := by
    filter_upwards [hM.continuous] with ω h
    exact (((continuous_stoppedProcess h τ).mul (hZc ω)).sub (hDc ω)).isRightContinuous
  have hsub := IsLocalMartingale.sub h𝓕 hMZ hI.isContinuousLocalMartingale.toIsLocalMartingale hMc
    (hI.isContinuousLocalMartingale.continuous.mono fun ω h ↦ h.isRightContinuous)
  refine IsLocalMartingale.congr_indistinguishable h𝓕 hsub ?_
  filter_upwards [(integration_by_parts h𝓕 hI' hJ hcov).1, hC.zero] with ω hω hω0 t
  have h1 := hω t
  rw [hJeq, hA0, hω0] at h1
  have h2 : stoppedProcess (fun t ω ↦ M t ω - finiteVariationIntegral V C t ω) τ t ω = stoppedProcess M τ t ω - A t ω := by
    change _ = _ - finiteVariationIntegral V (stoppedProcess C τ) t ω
    rw [finiteVariationIntegral_stoppedProcess_eq _ τ (hCv ω) (hCc ω).isRightContinuous]
    rfl
  rw [h2]
  change _ - D t ω - I t ω = _
  linear_combination h1

end Product

/-! ### The levels of the density -/

section Levels

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

/-- The first time `inf {t > 0 ; Z_t < 1 / (n + 1)}`. -/
noncomputable def densityLevelTime (Z : ℝ≥0 → Ω → ℝ) (n : ℕ) : Ω → WithTop ℝ≥0 :=
  hittingPos (fun t ω ↦ Real.toNNReal (1 - Z t ω)) (Set.Ioi (Real.toNNReal (1 - 1 / ((n : ℝ) + 1))))

private lemma level_nonneg (n : ℕ) : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
  rw [sub_nonneg, div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

private lemma mem_level_iff {z : ℝ} {n : ℕ} :
    Real.toNNReal (1 - z) ∈ Set.Ioi (Real.toNNReal (1 - 1 / ((n : ℝ) + 1))) ↔ z < 1 / ((n : ℝ) + 1) := by
  rw [Set.mem_Ioi, Real.toNNReal_lt_toNNReal_iff_of_nonneg (level_nonneg n)]
  constructor <;> intro h <;> linarith

/-- The levels of a continuous adapted process are optional times. No completeness is needed. -/
theorem isStoppingTime_densityLevelTime [𝓕.IsRightContinuous] (hZ : StronglyAdapted 𝓕 Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    (n : ℕ) : IsStoppingTime 𝓕 (densityLevelTime Z n) :=
  isStoppingTime_hittingPos_Ioi (fun t ↦ (measurable_const.sub (hZ t).measurable).real_toNNReal)
    (fun ω ↦ (continuous_real_toNNReal.comp (continuous_const.sub (hZc ω))).isRightContinuous) _

/-- Up to the level time included, `Z ≥ 1 / (n + 1)`, except perhaps at the time `0`. -/
theorem le_of_le_densityLevelTime {ω : Ω} (hZc : Continuous fun t ↦ Z t ω) {n : ℕ} {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : WithTop ℝ≥0) ≤ densityLevelTime Z n ω) : 1 / ((n : ℝ) + 1) ≤ Z s ω := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  refine ge_of_tendsto (hZc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] s) _) ?_
  filter_upwards [Ioo_mem_nhdsLT hs0] with r hr
  by_contra! h
  exact absurd (WithTop.coe_lt_coe.2 hr.2) (not_lt.2 (hs.trans (sInf_le ⟨r, ⟨hr.1, mem_level_iff.2 h⟩, rfl⟩)))

/-- If almost surely `Z` is bounded below by a positive number on every bounded interval, then its
levels are a localizing sequence. -/
theorem isLocalizingSequence_densityLevelTime [𝓕.IsRightContinuous] {Q : Measure Ω} (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) (hpos : ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ T → δ ≤ Z s ω) :
    IsLocalizingSequence 𝓕 (densityLevelTime Z) Q where
  isStoppingTime := isStoppingTime_densityLevelTime hZ hZc
  mono := .of_forall fun ω n k hnk ↦ monotone_hittingPos_Ioi _ ω
    (Real.toNNReal_le_toNNReal (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1))
  tendsto_top := by
    filter_upwards [hpos] with ω hω
    refine (WithTop.tendsto_nhds_top_iff _).2 fun T ↦ ?_
    obtain ⟨δ, hδ, hle⟩ := hω (T + 1)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    filter_upwards [eventually_ge_atTop N] with n hn
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one T)) (le_sInf ?_)
    rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
    refine WithTop.coe_le_coe.2 (le_of_not_ge fun h ↦ ?_)
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith [hle r h, mem_level_iff.1 hr]

end Levels

/-! ### Transformation of the drift -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], proof of Theorem 19.20: the process `M̃ = M - Z⁻¹ · [M, Z]`, stopped when `Z`
falls below `1 / (n + 1)`, is a local martingale for `Q`, with continuous paths for every `ω`. -/
theorem isLocalMartingale_stoppedProcess_girsanovTransform (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {M C : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C)
    (hCc : ∀ ω, Continuous fun t ↦ C t ω) (hCv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) (n : ℕ) :
    IsLocalMartingale 𝓕 Q (stoppedProcess (girsanovTransform M Z C) (densityLevelTime Z n)) ∧
      ∀ ω, Continuous fun t ↦ stoppedProcess (girsanovTransform M Z C) (densityLevelTime Z n) t ω := by
  let τ := densityLevelTime Z n
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_densityLevelTime hZ.stronglyAdapted hZc n
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (max (Z t ω) (1 / ((n : ℝ) + 1)))⁻¹
  have hVad : StronglyAdapted 𝓕 V := fun t ↦
    ((hZ.stronglyAdapted t).measurable.max measurable_const).inv.stronglyMeasurable
  have hVc (ω : Ω) : Continuous fun t ↦ V t ω :=
    ((hZc ω).max continuous_const).inv₀ fun t ↦ (lt_max_of_lt_right hn).ne'
  have hVeq (ω : Ω) (s : ℝ≥0) (hs0 : 0 < s) (hs : (s : WithTop ℝ≥0) ≤ τ ω) : V s ω = (Z s ω)⁻¹ := by
    simp only [V, max_eq_left (le_of_le_densityLevelTime (hZc ω) hs0 hs)]
  have hVZ (ω : Ω) (s : ℝ≥0) (hs0 : 0 < s) (hs : (s : WithTop ℝ≥0) ≤ τ ω) : Z s ω * V s ω = 1 := by
    rw [hVeq ω s hs0 hs]
    exact mul_inv_cancel₀ (hn.trans_le (le_of_le_densityLevelTime (hZc ω) hs0 hs)).ne'
  have hCad := stronglyAdapted_of_isCovariation hM.stronglyAdapted hZ.stronglyAdapted hC
  -- the stopped process, written with the bounded integrand
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - finiteVariationIntegral V C t ω
  have hXad : StronglyAdapted 𝓕 X := fun t ↦ (hM.stronglyAdapted t).sub
    (Kallenberg.Internal.Semimartingales.adapted_finiteVariationIntegral_of_isCadlag (fun t ↦ (hCad t).measurable)
      (fun ω ↦ (hCc ω).isRightContinuous) hCv (hVad.isStronglyProgressive_of_continuous hVc) t).stronglyMeasurable
  have hXc (ω : Ω) : Continuous fun t ↦ X t ω := (hMc ω).sub (continuous_pathIntegral (hCv ω) (hCc ω) fun t ↦
    integrableOn_pathVariationMeasure_of_continuous (hVc ω) _ t)
  have hXeq : stoppedProcess (girsanovTransform M Z C) τ = stoppedProcess X τ := by
    funext t ω
    change M _ ω - pathIntegral _ _ (min (t : WithTop ℝ≥0) (τ ω)).untopA = M _ ω - pathIntegral _ _ _
    rw [pathIntegral_congr _ fun s hs0 hs ↦ (hVeq ω s hs0 ?_).symm]
    refine (WithTop.coe_le_coe.2 hs).trans ?_
    rw [coe_untopA_min]
    exact min_le_right _ _
  have hXτad : StronglyAdapted 𝓕 (stoppedProcess X τ) := hXad.stoppedProcess hXc hτ
  have hXτc (ω : Ω) : Continuous fun t ↦ stoppedProcess X τ t ω := continuous_stoppedProcess (hXc ω) τ
  change IsLocalMartingale 𝓕 Q (stoppedProcess (girsanovTransform M Z C) τ) ∧
    ∀ ω, Continuous fun t ↦ stoppedProcess (girsanovTransform M Z C) τ t ω
  rw [hXeq]
  refine ⟨?_, hXτc⟩
  -- the product with the density, in the completed filtration
  have hZm : IsContinuousLocalMartingale 𝓕 P Z :=
    ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  obtain ⟨hrc, hcomp⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)
  have : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  have hprod := isLocalMartingale_stoppedProcess_sub_mul hcomp
    (isContinuousLocalMartingale_completed ⟨hM, .of_forall hMc⟩) (isContinuousLocalMartingale_completed hZm)
    (isCovariation_completed hC) hZc hCc hCv (stronglyAdapted_completed hVad) hVc (isStoppingTime_completed hτ) hVZ
  have hprodc (ω : Ω) : Continuous fun t ↦ stoppedProcess X τ t ω * Z t ω := (hXτc ω).mul (hZc ω)
  have hP : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ stoppedProcess X τ t ω * Z t ω :=
    isContinuousLocalMartingale_of_completed ⟨hprod, .of_forall hprodc⟩
      (fun t ↦ ((hXτad t).mul (hZ.stronglyAdapted t)).measurable) hprodc
  exact isLocalMartingale_of_isLocalMartingale_mul_of_isRightContinuous hZ (fun ω ↦ (hZc ω).isRightContinuous)
    (fun t ↦ (hXτad t).measurable) (fun ω ↦ (hXτc ω).isRightContinuous) hP.toIsLocalMartingale

/-- [kallenberg2021], Theorem 19.20, with no completeness, so that `Q` need not be absolutely
continuous with respect to `P` on the whole σ-field. The paths of `Z`, `M` and `C = [M, Z]` are
continuous, and those of `C` have locally finite variation, for every `ω`: a null set for `P` which
depends on the whole future could have positive measure for `Q`. -/
theorem isContinuousLocalMartingale_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {M C : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C)
    (hCc : ∀ ω, Continuous fun t ↦ C t ω) (hCv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) :
    IsContinuousLocalMartingale 𝓕 Q (girsanovTransform M Z C) := by
  have hCad := stronglyAdapted_of_isCovariation hM.stronglyAdapted hZ.stronglyAdapted hC
  have hcont : ∀ᵐ ω ∂Q, Continuous fun t ↦ girsanovTransform M Z C t ω := by
    filter_upwards [ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous hZ hZc (fun t ↦ (hCad t).measurable) hCc
      (.of_forall hCv)] with ω hω
    exact (hMc ω).sub (continuous_pathIntegral (hCv ω) (hCc ω) fun t ↦
      integrableOn_of_lintegral_lt_top (hZc ω).measurable.inv (hω t))
  refine ⟨Kallenberg.Internal.Semimartingales.isLocalMartingale_of_forall_stoppedProcess
    (stronglyAdapted_girsanovTransform hM.stronglyAdapted hZ.stronglyAdapted hZc hCad hCc hCv)
    (hcont.mono fun ω h ↦ h.isRightContinuous) (fun τ hτ ↦ ?_)
    (isLocalizingSequence_densityLevelTime hZ.stronglyAdapted hZc
      (ae_exists_pos_forall_le_of_isLocalDensity_of_isRightContinuous hZ fun ω ↦ (hZc ω).isRightContinuous))
    fun n ↦ (isLocalMartingale_stoppedProcess_girsanovTransform hZ hZc hM hMc hC hCc hCv n).1, hcont⟩
  rw [stoppedProcess_girsanovTransform M Z hCc hCv τ]
  exact stronglyAdapted_girsanovTransform (hM.stronglyAdapted.stoppedProcess hMc hτ) hZ.stronglyAdapted hZc
    (hCad.stoppedProcess hCc hτ) (fun ω ↦ continuous_stoppedProcess (hCc ω) τ)
    fun ω ↦ locallyBoundedVariationOn_stoppedProcess (hCv ω) τ

/-- [kallenberg2021], Theorem 19.20 (Girsanov, van Schuppen, Wong): let `Q = Z_t · P` on `𝓕 t` for
every `t`, where `Z` is continuous almost surely for `P`, and let `M` be a continuous local
martingale for `P`, with `C = [M, Z]` computed for `P`. Then `M̃ = M - Z⁻¹ · [M, Z]` is a continuous
local martingale for `Q` and the same filtration, which is right-continuous and complete for `P`. -/
theorem isContinuousLocalMartingale_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hC : IsCovariation 𝓕 P M Z C) : IsContinuousLocalMartingale 𝓕 Q (girsanovTransform M Z C) := by
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  -- versions which are regular for every `ω`
  obtain ⟨Z', hZ'ad, hZ'c, hZZ'⟩ := exists_continuous_indistinguishable h𝓕 hZ.stronglyAdapted hZc
  obtain ⟨M', hM'ad, hM'c, hMM'⟩ := exists_continuous_indistinguishable h𝓕 hM.stronglyAdapted hM.continuous
  obtain ⟨C', hC'ad, hC'r, hCC'⟩ := exists_continuous_indistinguishable_of_ae h𝓕
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hZ.stronglyAdapted hC) hC.continuous
    (p := fun x ↦ LocallyBoundedVariationOn x Set.univ) locallyBoundedVariationOn_zero hC.hasLocallyFiniteVariation
  have hZ' : IsLocalDensity 𝓕 P Q Z' := by
    refine ⟨hZ'ad, fun t ↦ ?_, fun t B hB ↦ ?_⟩
    · filter_upwards [hZ.nonneg t, hZZ'] with ω h1 h2
      rwa [← h2 t]
    · rw [hZ.measure_eq t B hB]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hZZ'] with ω h
      rw [h t]
  have hreg := isContinuousLocalMartingale_girsanovTransform_of_continuous hZ' hZ'c
    (IsLocalMartingale.congr_indistinguishable h𝓕 hM.toIsLocalMartingale hMM') hM'c
    (IsCovariation.congr h𝓕 hC hMM' hZZ' hCC') (fun ω ↦ (hC'r ω).1) fun ω ↦ (hC'r ω).2
  -- return to the given processes
  have hind : Indistinguishable P (girsanovTransform M' Z' C') (girsanovTransform M Z C) := by
    filter_upwards [hZZ', hMM', hCC'] with ω h1 h2 h3 t
    simp only [girsanovTransform, finiteVariationIntegral, h1, h2, h3]
  have hindQ : Indistinguishable Q (girsanovTransform M' Z' C') (girsanovTransform M Z C) := hQP.ae_le hind
  obtain ⟨τ, hτ, hmart⟩ := hreg.exists_localizing
  refine ⟨⟨stronglyAdapted_of_indistinguishable h𝓕 hreg.stronglyAdapted hind, τ, hτ, fun n ↦ ?_⟩, ?_⟩
  · refine (hmart n).congr (fun t ↦ stronglyMeasurable_of_ae_eq h𝓕 ((hmart n).stronglyAdapted t) ?_) fun t ↦ ?_
    · filter_upwards [hind] with ω h
      simp only [stoppedProcess, h]
    · filter_upwards [hindQ] with ω h
      simp only [stoppedProcess, h]
  · filter_upwards [hreg.continuous, hindQ] with ω h1 h2
    simpa only [h2] using h1

end Girsanov

end Kallenberg.Internal.BrownianCalculus
