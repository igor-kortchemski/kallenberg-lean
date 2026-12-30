/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovIntegrals
public import Kallenberg.Internal.BrownianCalculus.GirsanovIntegralTransformation
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.PathAlgebra

/-! # Auxiliary results: the transformation commutes with stochastic integration, no completeness

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`.

The main step is the decomposition `M = M̃ + Z⁻¹ · C` for `Q`, where `C = [M, Z]` has locally finite
variation only almost surely. For every time `T`, the process `M̃` is a local martingale up to `T`
for the probability `Z_T · P`, which is equal to `Q` on `𝓕 T`. It has a version progressive for `𝓕`,
which is therefore a local martingale for `Q`. Then `V · M` and `[V · M, Z]` are computed for `Q`
alone. The integral for `P` is a special case, since it is a version of the integral for `Q`, with
the same covariation with `Z`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### Events at the integer times -/

section Events

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

/-- Let `Q = Z_t · P` on `𝓕 t` for every `t`. If the event `E n` is in `𝓕 n` and almost sure for
`P`, for every `n`, then almost surely for `Q` all the events `E n` hold. The measure `Q` need not
be absolutely continuous with respect to `P` on the whole σ-field. -/
theorem ae_forall_of_forall_nat (hZ : IsLocalDensity 𝓕 P Q Z) {E : ℕ → Set Ω} (hE : ∀ n : ℕ, MeasurableSet[𝓕 (n : ℝ≥0)] (E n))
    (h : ∀ n, ∀ᵐ ω ∂P, ω ∈ E n) : ∀ᵐ ω ∂Q, ∀ n, ω ∈ E n :=
  ae_all_iff.2 fun n ↦ hZ.absolutelyContinuous_on (A := (E n)ᶜ) (hE n).compl (h n)

end Events

/-! ### One path -/

section Path

end Path

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! ### The decomposition of a local martingale for the new measure -/

/-- [kallenberg2021], Theorem 19.20, with no completeness, for the filtration completed for `Q`: the
paths of `Z`, `M` and `C = [M, Z]` are continuous for every `ω`, and those of `C` have locally
finite variation almost surely for `P` only. Then `M̃ = M - Z⁻¹ · C` is a continuous local
martingale for `Q`. -/
theorem isContinuousLocalMartingale_completed_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω) :
    IsContinuousLocalMartingale (𝓕.completed Q) Q.completion (girsanovTransform M Z C) := by
  obtain ⟨hrcP, hcompP⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)
  obtain ⟨hrcQ, hcompQ⟩ := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  have hQc : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hZm : IsContinuousLocalMartingale (𝓕.completed P) P.completion Z := isContinuousLocalMartingale_completed
    ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  have hMm : IsContinuousLocalMartingale (𝓕.completed P) P.completion M := isContinuousLocalMartingale_completed hM
  have hCm : IsCovariation (𝓕.completed P) P.completion Z M C := isCovariation_comm.1 (isCovariation_completed hC)
  have hCad : Adapted 𝓕 C := (stronglyAdapted_of_isCovariation hM.stronglyAdapted hZ.stronglyAdapted hC).adapted
  have hCP : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ := hC.hasLocallyFiniteVariation
  have hCQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ :=
    hasLocallyFiniteVariation_of_isLocalDensity hZ hCad hCc hC.hasLocallyFiniteVariation
  let Y : ℝ≥0 → Ω → ℝ := girsanovTransform M Z C
  have hYc : ∀ᵐ ω ∂Q, Continuous fun t ↦ Y t ω := by
    filter_upwards [ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous hZ hZc hCad hCc hC.hasLocallyFiniteVariation, hCQ]
      with ω h1 h2
    exact (hMc ω).sub (continuous_pathIntegral h2 (hCc ω) fun t ↦ integrableOn_of_lintegral_lt_top (hZc ω).measurable.inv (h1 t))
  -- `Y T` is equal to a variable measurable for `𝓕 T`, on the event that `C` has locally finite variation
  have hZi : IsStronglyProgressive 𝓕 fun s ω ↦ (Z s ω)⁻¹ := fun t ↦
    ((hZ.stronglyAdapted.isStronglyProgressive_of_continuous hZc) t).measurable.inv.stronglyMeasurable
  have hJ (T : ℝ≥0) : ∃ J : Ω → ℝ, Measurable[𝓕 T] J ∧ ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ → Y T ω = J ω := by
    obtain ⟨H, F, J, -, -, hJ, -, h⟩ := exists_measurable_integrals hCad hZi (T := T) (G := Set.univ) MeasurableSet.univ
      fun ω _ ↦ (hCc ω).continuousOn
    refine ⟨fun ω ↦ M T ω - J ω, (hM.stronglyAdapted T).measurable.sub hJ, fun ω hω ↦ ?_⟩
    exact congrArg (M T ω - ·) (h ω _ (Set.mem_univ ω) (fun _ _ ↦ rfl) (hCc ω) hω).2.2.symm
  choose J hJm hYJ using hJ
  have hYad : Adapted (𝓕.completed P) Y := fun t ↦
    (P.measurable_completionWithin_iff (𝓕 t) (𝓕.le _) (Y t)).2 ⟨J t, hJm t, hCP.mono fun ω h ↦ hYJ t ω h⟩
  obtain ⟨N, G, hN, hG, hGc, hNY⟩ := exists_progressive_version_of_adapted_completed hYad
  -- the probabilities `Z_T · P`
  choose R hRp hRP hRQ hRZ using exists_isLocalDensity_completed_stoppedProcess hZ
  have hRae (T : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[𝓕 T] E) (h : ∀ᵐ ω ∂R T, ω ∈ E) : ∀ᵐ ω ∂Q, ω ∈ E := by
    have h1 : Q Eᶜ = 0 := (hRQ T _ hE.compl).symm.trans h
    exact h1
  let L : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun T ↦
    girsanovTransform M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) (stoppedProcess C fun _ ↦ (T : WithTop ℝ≥0))
  have hL (T : ℝ≥0) : IsContinuousLocalMartingale (𝓕.completed P) (R T) (L T) :=
    isContinuousLocalMartingale_girsanovTransform hcompP (hRZ T) (.of_forall fun ω ↦ continuous_stoppedProcess (hZc ω) _) hMm
      (isCovariation_comm.1 (isCovariation_stoppedProcess hcompP hZm hMm hCm (isStoppingTime_const (𝓕.completed P) T)).1)
  have hLY (T : ℝ≥0) (ω : Ω) (hω : LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) (t : ℝ≥0) (ht : t ≤ T) : L T t ω = Y t ω := by
    change M t ω - _ = M t ω - _
    rw [finiteVariationIntegral_stoppedProcess_eq _ _ hω (hCc ω).isRightContinuous]
    simp only [stoppedProcess, untopA_min_coe, min_eq_left ht, finiteVariationIntegral]
    congr 1
    exact pathIntegral_congr _ fun s _ hs ↦ by rw [min_eq_left (hs.trans ht)]
  have hNL (T : ℝ≥0) : ∀ᵐ ω ∂R T, ω ∈ G T ∧ (∀ t ≤ T, N t ω = L T t ω) ∧ N T ω = J T ω := by
    filter_upwards [(hRP T).ae_le hNY, (hL T).continuous, (hRP T).ae_le hCP] with ω h1 h2 h3
    obtain ⟨h4, h5⟩ := h1 T (h2.continuousOn.congr fun t ht ↦ (hLY T ω h3 t ht.2).symm)
    exact ⟨h4, fun t ht ↦ (h5 t ht).trans (hLY T ω h3 t ht).symm, (h5 T le_rfl).trans (hYJ T ω h3)⟩
  have hNc : ∀ᵐ ω ∂Q, Continuous fun t ↦ N t ω := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hRae n (hG n) ((hNL n).mono fun ω h ↦ h.1)] with ω hω
    exact continuous_of_forall_nat_continuousOn fun n ↦ hGc _ ω (hω n)
  have hNl : IsLocalMartingale 𝓕 Q N :=
    Kallenberg.Internal.Semimartingales.isLocalMartingale_of_isLocalMartingale_stoppedProcess_nat hN.stronglyAdapted
      (hNc.mono fun ω h ↦ h.isRightContinuous) (fun τ hτ ↦ hN.stronglyAdapted_stoppedProcess hτ) fun n ↦
        isLocalMartingale_stoppedProcess_const_of_completed (hRP n) (hRQ n) hN (hL n).toIsLocalMartingale
          ((hNL n).mono fun ω h ↦ h.2.1)
  -- the version is equal to `Y` almost surely for `Q`
  have hNYQ : Indistinguishable Q N Y := by
    refine indistinguishable_of_forall_ae_eq hNc hYc fun T ↦ ?_
    have h1 : ∀ᵐ ω ∂Q, ω ∈ {ω | N T ω = J T ω} :=
      hRae T (measurableSet_eq_fun (hN.stronglyAdapted T).measurable (hJm T)) ((hNL T).mono fun ω h ↦ h.2.2)
    filter_upwards [h1, hCQ] with ω h2 h3
    exact h2.trans (hYJ T ω h3).symm
  exact IsContinuousLocalMartingale.congr hcompQ (isContinuousLocalMartingale_completed ⟨hNl, hNc⟩) (indistinguishable_completion_iff.2 hNYQ)

/-- [kallenberg2021], Proposition 19.21 (i), for a continuous local martingale `M` for `P`, with no
completeness: `Z`, `M` and `C = [M, Z]` are continuous for every `ω`. For `Q` and the filtration
completed for `Q`, the canonical decomposition of `M` is `M = M̃ + Z⁻¹ · C`. -/
theorem isContinuousSemimartingaleDecomposition_completed_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω) :
    IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion M (girsanovTransform M Z C)
      (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) := by
  obtain ⟨hrcQ, hcompQ⟩ := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hQc : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hCad : Adapted 𝓕 C := (stronglyAdapted_of_isCovariation hM.stronglyAdapted hZ.stronglyAdapted hC).adapted
  have hZi : IsStronglyProgressive 𝓕 fun s ω ↦ (Z s ω)⁻¹ := fun t ↦
    ((hZ.stronglyAdapted.isStronglyProgressive_of_continuous hZc) t).measurable.inv.stronglyMeasurable
  have hV : IsVariationIntegrand (𝓕.completed Q) Q.completion C fun s ω ↦ (Z s ω)⁻¹ :=
    ⟨isStronglyProgressive_completed hZi, ae_completion_iff.2
      (ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous hZ hZc hCad hCc hC.hasLocallyFiniteVariation)⟩
  have hCQ : HasLocallyFiniteVariation Q C := hasLocallyFiniteVariation_of_isLocalDensity hZ hCad hCc hC.hasLocallyFiniteVariation
  obtain ⟨h1, h2, h3, h4⟩ := finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation hcompQ
    (adapted_completed hCad) (.of_forall hCc) hCQ hV
  exact ⟨adapted_completed hM.stronglyAdapted.adapted,
    isContinuousLocalMartingale_completed_girsanovTransform_of_continuous hZ hZc hM hMc hC hCc, h1, h2, h3, h4,
    .of_forall fun _ _ ↦ (sub_add_cancel _ _).symm⟩

/-! ### The integral of a process in `L_Q(M)` -/

/-- [kallenberg2021], Proposition 19.21 (i), with no completeness: for `Q`, the covariation of `M̃`
and of the martingale part `N` of `Z` is `C = [M, Z]`, computed for `P`. The processes `Z`, `M` and
`C` are continuous for every `ω`. -/
theorem isCovariation_completed_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {M C N B : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hN : IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion Z N B) :
    IsCovariation (𝓕.completed Q) Q.completion (girsanovTransform M Z C) N C := by
  obtain ⟨hrcQ, hcompQ⟩ := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hQc : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  have hMZ : IsSemimartingaleCovariation 𝓕 P M Z C :=
    ⟨M, _, Z, _, isContinuousSemimartingaleDecomposition_self hM, isContinuousSemimartingaleDecomposition_self hZm, hC⟩
  exact (isSemimartingaleCovariation_iff hcompQ
    (isContinuousSemimartingaleDecomposition_completed_girsanovTransform_of_continuous hZ hZc hM hMc hC hCc) hN C).1
    ((isSemimartingaleCovariation_completed_iff_indistinguishable_of_continuous hZ hZc hMc hZc hMZ hCc C).2 (Indistinguishable.refl Q C))

/-- [kallenberg2021], proof of Proposition 19.21 (iii), the drift, with no completeness: if `V` is
in `L_Q(M̃)`, then almost surely for `Q`, for every `t`, `V` is integrable on `(0, t]` for the
variation of `Z⁻¹ · C`, and `V · (Z⁻¹ · C) = Z⁻¹ · (V · C)`, with `C = [M, Z]`. Nothing is assumed
on `V` for `P`. -/
theorem ae_forall_integrableOn_and_finiteVariationIntegral_comm_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {M C V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hV : IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C s ω) ∧
      finiteVariationIntegral V (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) t ω =
        finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (finiteVariationIntegral V C) t ω := by
  obtain ⟨hrcQ, hcompQ⟩ := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hQc : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  have hCad : Adapted 𝓕 C := (stronglyAdapted_of_isCovariation hM.stronglyAdapted hZ.stronglyAdapted hC).adapted
  obtain ⟨N, B, hN⟩ := isContinuousSemimartingale_completed
    (isContinuousSemimartingale_of_isLocalDensity_of_continuous hZ hZc ⟨Z, _, isContinuousSemimartingaleDecomposition_self hZm⟩ hZc)
  -- the inequality of Kunita and Watanabe for `Q`
  have hVC := isVariationIntegrand_covariation hcompQ
    (isContinuousLocalMartingale_completed_girsanovTransform_of_continuous hZ hZc hM hMc hC hCc) hN.isContinuousLocalMartingale hV
    (isCovariation_completed_girsanovTransform_of_continuous hZ hZc hM hMc hC hCc hN)
  filter_upwards [hasLocallyFiniteVariation_of_isLocalDensity hZ hCad hCc hC.hasLocallyFiniteVariation, ae_completion_iff.1 hVC.lt_top,
    ae_forall_iInf_pos_of_isLocalDensity_of_isRightContinuous hZ fun ω ↦ (hZc ω).isRightContinuous,
    ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous hZ hZc hCad hCc hC.hasLocallyFiniteVariation] with ω hCω hVω hpos hinv t
  have hv (t : ℝ≥0) := integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive hV.isStronglyProgressive ω) (hVω t)
  have hz (t : ℝ≥0) := integrableOn_of_lintegral_lt_top (hZc ω).measurable.inv (hinv t)
  have hvz := integrableOn_mul_inv_of_iInf_pos (hZc ω).measurable (hpos t) (hv t)
  exact ⟨(integrableOn_pathVariationMeasure_pathIntegral_iff hCω (hCc ω).isRightContinuous hz _ t).2 hvz,
    pathIntegral_pathIntegral_comm hCω (hCc ω).isRightContinuous hv hz t hvz⟩

/-- [kallenberg2021], Proposition 19.21 (iii), "whenever either side exists", with no completeness:
`Z`, `M` and `C = [M, Z]` are continuous for every `ω`. Here `Y = V · M` and `D = [Y, Z]` are
computed for `Q`. -/
theorem isStochasticIntegral_girsanovTransform_of_isSemimartingaleIntegrand_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (V : ℝ≥0 → Ω → ℝ) :
    (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V ↔
      IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) ∧
      (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V → ∀ Y D : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegral (𝓕.completed Q) Q.completion M V Y →
          IsSemimartingaleCovariation (𝓕.completed Q) Q.completion Y Z D →
            IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform Y Z D)) := by
  obtain ⟨hrcQ, hcompQ⟩ := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hQc : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  obtain ⟨N, B, hN⟩ := isContinuousSemimartingale_completed
    (isContinuousSemimartingale_of_isLocalDensity_of_continuous hZ hZc ⟨Z, _, isContinuousSemimartingaleDecomposition_self hZm⟩ hZc)
  have hMd := isContinuousSemimartingaleDecomposition_completed_girsanovTransform_of_continuous hZ hZc hM hMc hC hCc
  have hCt := isCovariation_completed_girsanovTransform_of_continuous hZ hZc hM hMc hC hCc hN
  obtain ⟨E, hE, -⟩ := exists_isCovariation hcompQ hMd.isContinuousLocalMartingale hMd.isContinuousLocalMartingale
  have hdrift (hV : IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) :
      IsVariationIntegrand (𝓕.completed Q) Q.completion (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) V := by
    refine ⟨hV.isStronglyProgressive, ae_completion_iff.2 ?_⟩
    filter_upwards [ae_forall_integrableOn_and_finiteVariationIntegral_comm_of_continuous hZ hZc hM hMc hC hCc hV] with ω h t
    exact (h t).1.2
  have hiff : IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V ↔
      IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, _, hMd, h, hdrift h⟩⟩
    have hprog : IsStronglyProgressive (𝓕.completed Q) V := by
      obtain ⟨_, _, -, h', -⟩ := h
      exact h'.isStronglyProgressive
    exact ((isSemimartingaleIntegrand_iff hcompQ hMd hE hprog).1.1 h).1
  refine ⟨hiff, fun hVM Y D hY hD ↦ ?_⟩
  have hV := hiff.1 hVM
  obtain ⟨J, hJ, -⟩ := exists_isStochasticIntegral hcompQ hMd.isContinuousLocalMartingale hV
  have hYd := ((isSemimartingaleIntegral_iff hcompQ hMd hJ (hdrift hV)).2 Y).1 hY
  -- `[Y, Z] = V · C` for `Q`
  have hDC := isCovariation_unique hcompQ hJ.isContinuousLocalMartingale hN.isContinuousLocalMartingale
    ((isSemimartingaleCovariation_iff hcompQ hYd hN D).1 hD) (hJ.isCovariation _ C hN.isContinuousLocalMartingale hCt)
  refine isStochasticIntegral_congr hcompQ hJ (Indistinguishable.refl _ _) (indistinguishable_completion_iff.2 ?_)
  filter_upwards [indistinguishable_completion_iff.1 hYd.indistinguishable, indistinguishable_completion_iff.1 hDC,
    ae_forall_integrableOn_and_finiteVariationIntegral_comm_of_continuous hZ hZc hM hMc hC hCc hV] with ω h1 h2 h3 t
  have h4 : finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) D t ω =
      finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (finiteVariationIntegral V C) t ω :=
    congrArg (fun x ↦ pathIntegral (fun s ↦ (Z s ω)⁻¹) x t) (funext h2)
  have h5 : girsanovTransform Y Z D t ω = Y t ω - finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) D t ω := rfl
  have key {g y j a b c : ℝ} (e1 : g = y - b) (e2 : y = j + a) (e3 : b = c) (e4 : a = c) : j = g := by
    rw [e1, e2, e3, e4, add_sub_cancel_right]
  exact key h5 (h1 t) h4 (h3 t).2

/-! ### The integral of a process in `L_P(M)` -/

/-- [kallenberg2021], Proposition 19.21 (iii), for `V` in `L_P(M)`, with no completeness: `Z`, `M`,
`I = V · M`, `C = [M, Z]` and `D = [I, Z]` are continuous for every `ω`, `V` is progressive for `𝓕`,
and `I` is adapted to `𝓕`. Then `C` and `D` are adapted to `𝓕` as well. -/
theorem isStochasticIntegral_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {M V I C D : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hV : IsStronglyProgressive 𝓕 V)
    (hI : IsStochasticIntegral (𝓕.completed P) P.completion M V I) (hIa : Adapted 𝓕 I) (hIc : ∀ ω, Continuous fun t ↦ I t ω)
    (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hD : IsCovariation 𝓕 P I Z D) (hDc : ∀ ω, Continuous fun t ↦ D t ω) :
    IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform I Z D) := by
  obtain ⟨hrcP, hcompP⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  have hIm : IsContinuousLocalMartingale 𝓕 P I := isContinuousLocalMartingale_of_completed hI.isContinuousLocalMartingale hIa hIc
  have hMd := isContinuousSemimartingaleDecomposition_self hM
  -- `I` is a version of the integral for `Q`
  have hVP : IsSemimartingaleIntegrand (𝓕.completed P) P.completion M V :=
    ⟨M, _, isContinuousSemimartingaleDecomposition_self hI.integrator, hI.integrand, hI.integrand.isStronglyProgressive,
      .of_forall fun ω t ↦ by simp [pathVariationMeasure_const 0]⟩
  obtain ⟨hVQ, hint⟩ := isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed_of_continuous hZ hZc ⟨M, _, hMd⟩ hMc hV hVP
  have hIQ := (hint I hIa hIc (((isSemimartingaleIntegral_special_cases hcompP).1 M hI.integrator hI.integrand).2 hI) I).2
    (Indistinguishable.refl Q I)
  -- `D` is a version of the covariation of `I` and `Z` for `Q`
  have hDQ := (isSemimartingaleCovariation_completed_iff_indistinguishable_of_continuous hZ hZc hIc hZc
    ⟨I, _, Z, _, isContinuousSemimartingaleDecomposition_self hIm, isContinuousSemimartingaleDecomposition_self hZm, hD⟩ hDc D).2
    (Indistinguishable.refl Q D)
  exact (isStochasticIntegral_girsanovTransform_of_isSemimartingaleIntegrand_of_continuous hZ hZc hM hMc hC hCc V).2 hVQ I D hIQ hDQ

end Main

end Kallenberg.Internal.BrownianCalculus
