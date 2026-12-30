/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovSemimartingales
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.BrownianCalculus.Covariation

/-! # Auxiliary results: stochastic integrals under the change of measure, complete filtration

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`.

The integral `V · M̃` for `Q` is identified through its covariations: for `I = V · M` computed for
`P`, the process `Ĩ = I - Z⁻¹ · [I, Z]` is a continuous local martingale for `Q`, and the
covariations of `Ĩ` and `M̃` for `Q` are those of `I` and `M` for `P`. So `Ĩ - V · M̃` has quadratic
variation `0`. The integrals for the two drifts are then compared for each `ω`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### Characterization of the integral by two covariations -/

section Characterization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Characterization of the integral `V · M` of [kallenberg2021], Theorem 18.11, by two
covariations: a continuous local martingale `I`, `0` at time `0`, is a version of `V · M` as soon as
`[I, M] = V · [M]` and `[I, I] = V · (V · [M])`. -/
theorem isStochasticIntegral_of_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M V I B : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hV : IsMartingaleIntegrand 𝓕 P M V) (hI : IsContinuousLocalMartingale 𝓕 P I) (hI0 : ∀ᵐ ω ∂P, I 0 ω = 0) (hB : IsCovariation 𝓕 P M M B)
    (hIM : IsCovariation 𝓕 P I M (finiteVariationIntegral V B))
    (hII : IsCovariation 𝓕 P I I (finiteVariationIntegral V (finiteVariationIntegral V B))) : IsStochasticIntegral 𝓕 P M V I := by
  obtain ⟨J, hJ, -⟩ := exists_isStochasticIntegral h𝓕 hM hV
  have hJm := hJ.isContinuousLocalMartingale
  have hJI := hJ.isCovariation I _ hI (isCovariation_comm.1 hIM)
  have hJJ := hJ.isCovariation J _ hJm (isCovariation_comm.1 (hJ.isCovariation M B hM hB))
  have hDm : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ 1 * J t ω + -1 * I t ω :=
    IsContinuousLocalMartingale.add h𝓕 (IsContinuousLocalMartingale.const_mul hJm 1) (IsContinuousLocalMartingale.const_mul hI (-1))
  have h1 := isCovariation_linear h𝓕 hJm hI hI hJI hII 1 (-1)
  have h2 := isCovariation_linear h𝓕 hJm hI hJm hJJ (isCovariation_comm.1 hJI) 1 (-1)
  have h3 := isCovariation_linear_right h𝓕 hDm hJm hI h2 h1 1 (-1)
  have h4 := indistinguishable_zero_of_isCovariation_zero h𝓕 hDm
    (by filter_upwards [hJ.zero, hI0] with ω h5 h6; simp [h5, h6])
    (IsCovariation.congr h𝓕 h3 (Indistinguishable.refl P _) (Indistinguishable.refl P _) (.of_forall fun _ _ ↦ by ring))
  refine isStochasticIntegral_congr h𝓕 hJ (Indistinguishable.refl P M) ?_
  filter_upwards [h4] with ω h t
  linarith [h t]

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P] in
/-- A progressive process for `𝓕` is progressive for the completed filtration. -/
theorem isStronglyProgressive_completed {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V) : IsStronglyProgressive (𝓕.completed P) V :=
  fun t ↦ (hV t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (P.le_completionWithin (𝓕 t) (𝓕.le t))))

end Characterization

/-! ### Transfer of the covariations and of the integral of a local martingale -/

section Transfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 19.21 (i), for the transformed local martingales: `[M̃, Ñ]`
computed for `Q` is `[M, N]` computed for `P`. -/
theorem isCovariation_completed_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M N C D G : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hC : IsCovariation 𝓕 P M Z C) (hD : IsCovariation 𝓕 P N Z D) (hG : IsCovariation 𝓕 P M N G) :
    IsCovariation (𝓕.completed Q) Q.completion (girsanovTransform M Z C) (girsanovTransform N Z D) G := by
  have hcomp := isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeRightContinuous : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have nodeProbability : IsProbabilityMeasure Q.completion := ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩
  have hMd := isContinuousSemimartingaleDecomposition_self hM
  have hNd := isContinuousSemimartingaleDecomposition_self hN
  exact (isSemimartingaleCovariation_iff hcomp.2.1
    (isContinuousSemimartingaleDecomposition_completed (isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc hMd hC))
    (isContinuousSemimartingaleDecomposition_completed (isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc hNd hD)) G).1
    ((isSemimartingaleCovariation_completed_iff_indistinguishable h𝓕 hZ hZc ⟨M, _, N, _, hMd, hNd, hG⟩ G).2 (Indistinguishable.refl Q G))

/-- [kallenberg2021], Proposition 19.21 (iii), for `V` in `L_P(M)`: if `I = V · M`, `C = [M, Z]` and
`D = [I, Z]` for `P`, then `I - Z⁻¹ · D` is a version of the integral of `V` with respect to
`M - Z⁻¹ · C`, for `Q` and the filtration completed for `Q`. -/
theorem isStochasticIntegral_completed_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M V I C D : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I)
    (hC : IsCovariation 𝓕 P M Z C) (hD : IsCovariation 𝓕 P I Z D) :
    IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform I Z D) := by
  have hcomp := isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeRightContinuous : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have nodeProbability : IsProbabilityMeasure Q.completion := ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  have hM := hI.integrator
  have hIm := hI.isContinuousLocalMartingale
  obtain ⟨B, hB, -⟩ := exists_isCovariation h𝓕 hM hM
  have hIM := hI.isCovariation M B hM hB
  have hII := hI.isCovariation I _ hIm (isCovariation_comm.1 hIM)
  have hMt := (hcomp.2.2 _).1 (isContinuousLocalMartingale_girsanovTransform h𝓕 hZ hZc hM hC)
  have hIt := (hcomp.2.2 _).1 (isContinuousLocalMartingale_girsanovTransform h𝓕 hZ hZc hIm hD)
  have hBt := isCovariation_completed_girsanovTransform h𝓕 hZ hZc hM hM hC hC hB
  have hVfin := (((isMartingaleIntegrand_iff_and_stepProcess h𝓕 hM hB).1 V).1 hI.integrand).2
  have hVt : IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V :=
    ((isMartingaleIntegrand_iff_and_stepProcess hcomp.2.1 hMt hBt).1 V).2
      ⟨isStronglyProgressive_completed hI.integrand.isStronglyProgressive, ae_completion_iff.2 (hQP.ae_le hVfin)⟩
  have hzero : ∀ᵐ ω ∂Q, girsanovTransform I Z D 0 ω = 0 := by
    filter_upwards [hQP.ae_le hI.zero] with ω h
    simp only [girsanovTransform, finiteVariationIntegral, pathIntegral_zero_time, h, sub_zero]
  exact isStochasticIntegral_of_isCovariation hcomp.2.1 hMt hVt hIt (ae_completion_iff.2 hzero) hBt
    (isCovariation_completed_girsanovTransform h𝓕 hZ hZc hIm hM hD hC hIM)
    (isCovariation_completed_girsanovTransform h𝓕 hZ hZc hIm hIm hD hD hII)

end Transfer

/-! ### The drift -/

section Drift

/-- Comparison of the drifts for one path: if `v` is integrable for `|da|` and `|dc|`, and `z` for
`|dc|` and for `|d(v · c)|`, then `v` is integrable for the variation of `a + z · c`, and
`v · (a + z · c) = v · a + z · (v · c)`. -/
private lemma pathIntegral_add_pathIntegral {a c v z : ℝ≥0 → ℝ} (ha : LocallyBoundedVariationOn a Set.univ) (hac : IsRightContinuous a)
    (hc : LocallyBoundedVariationOn c Set.univ) (hcc : IsRightContinuous c)
    (hva : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure a)) (hvc : ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure c))
    (hzc : ∀ t, IntegrableOn z (Set.Ioc 0 t) (pathVariationMeasure c))
    (hzv : ∀ t, IntegrableOn z (Set.Ioc 0 t) (pathVariationMeasure (pathIntegral v c))) (t : ℝ≥0) :
    IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ a s + pathIntegral z c s) ∧
      pathIntegral v (fun s ↦ a s + pathIntegral z c s) t = pathIntegral v a t + pathIntegral z (pathIntegral v c) t := by
  have h1 : IntegrableOn (fun s ↦ z s * v s) (Set.Ioc 0 t) (pathVariationMeasure c) :=
    (integrableOn_pathVariationMeasure_pathIntegral_iff hc hcc hvc z t).1 (hzv t)
  have h2 : IntegrableOn (fun s ↦ v s * z s) (Set.Ioc 0 t) (pathVariationMeasure c) := by simpa only [mul_comm] using h1
  have h3 : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure (pathIntegral z c)) :=
    (integrableOn_pathVariationMeasure_pathIntegral_iff hc hcc hzc v t).2 h2
  have hj := locallyBoundedVariationOn_pathIntegral hc hcc hzc
  have hjc := isRightContinuous_pathIntegral hc hcc hzc
  refine ⟨((hva t).add_measure h3).mono_measure (pathVariationMeasure_add_le ha hac hj hjc), ?_⟩
  rw [pathIntegral_add_integrator ha hac hj hjc (hva t) h3, pathIntegral_pathIntegral hc hcc hzc h2, pathIntegral_pathIntegral hc hcc hvc h1]
  exact congrArg _ (pathIntegral_congr c fun s _ _ ↦ mul_comm _ _)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], proof of Proposition 19.21 (ii), the drift: let `V` be in `L_P(M)` and in
`L_P(A)`, with `C = [M, Z]` for `P`. Then almost surely for `Q`, for every `t`, `V` is integrable on
`(0, t]` for the variation of `Ã = A + Z⁻¹ · C`, and `V · Ã = V · A + Z⁻¹ · (V · C)`. -/
theorem ae_forall_integrableOn_and_finiteVariationIntegral_drift (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M V A C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMV : IsMartingaleIntegrand 𝓕 P M V) (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hA : HasLocallyFiniteVariation P A)
    (hAV : IsVariationIntegrand 𝓕 P A V) (hC : IsCovariation 𝓕 P M Z C) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
      IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ A s ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C s ω) ∧
      finiteVariationIntegral V (fun s ω ↦ A s ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C s ω) t ω =
        finiteVariationIntegral V A t ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (finiteVariationIntegral V C) t ω := by
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), hZc⟩
  have hCV := isVariationIntegrand_covariation h𝓕 hM hZm hMV hC
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hM hMV
  have hD := hI.isCovariation Z C hZm hC
  filter_upwards [hQP.ae_le hZc, hQP.ae_le hAc, hQP.ae_le hA, hQP.ae_le hAV.lt_top, hQP.ae_le hC.continuous,
    hQP.ae_le hC.hasLocallyFiniteVariation, hQP.ae_le hCV.lt_top,
    ae_forall_lintegral_inv_lt_top_of_isLocalDensity h𝓕 hZ hZc hC.continuous hC.hasLocallyFiniteVariation,
    ae_forall_lintegral_inv_lt_top_of_isLocalDensity h𝓕 hZ hZc hD.continuous hD.hasLocallyFiniteVariation]
    with ω hZω hAcω hAω hAVω hCcω hCω hCVω h1 h2 t
  have hVm := measurable_section_of_isStronglyProgressive hAV.isStronglyProgressive ω
  exact pathIntegral_add_pathIntegral hAω hAcω.isRightContinuous hCω hCcω.isRightContinuous
    (fun t ↦ integrableOn_of_lintegral_lt_top hVm (hAVω t)) (fun t ↦ integrableOn_of_lintegral_lt_top hVm (hCVω t))
    (fun t ↦ integrableOn_of_lintegral_lt_top hZω.measurable.inv (h1 t))
    (fun t ↦ integrableOn_of_lintegral_lt_top hZω.measurable.inv (h2 t)) t

end Drift

/-! ### The integral of a semi-martingale -/

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 19.21 (ii): `L_P(X) ⊆ L_Q(X)`, and `(V · X)_P = (V · X)_Q` almost
surely for `Q`, for every `V` in `L_P(X)`. If `Y` is a version of the integral for `P`, then the
versions of the integral for `Q` are the processes equal to `Y` almost surely for `Q`, at all times
together. The class `L_Q(X)` and the integral for `Q` are taken for the filtration completed for
`Q`. -/
theorem isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {X V : ℝ≥0 → Ω → ℝ} (hV : IsSemimartingaleIntegrand 𝓕 P X V) :
    IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion X V ∧ ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y →
      ∀ Y' : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral (𝓕.completed Q) Q.completion X V Y' ↔ Indistinguishable Q Y' Y := by
  have hcomp := isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeRightContinuous : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have nodeProbability : IsProbabilityMeasure Q.completion := ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  have hZm : IsContinuousLocalMartingale 𝓕 P Z := ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), hZc⟩
  obtain ⟨M, A, hX, hMV, hAV⟩ := hV
  have hM := hX.isContinuousLocalMartingale
  obtain ⟨C, hC, -⟩ := exists_isCovariation h𝓕 hM hZm
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral h𝓕 hM hMV
  have hD := hI.isCovariation Z C hZm hC
  have hXt := isContinuousSemimartingaleDecomposition_completed (isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc hX hC)
  have hIt := isStochasticIntegral_completed_girsanovTransform h𝓕 hZ hZc hI hC hD
  have hdrift := ae_forall_integrableOn_and_finiteVariationIntegral_drift h𝓕 hZ hZc hM hMV hX.continuous_variation
    hX.hasLocallyFiniteVariation hAV hC
  have hAt : IsVariationIntegrand (𝓕.completed Q) Q.completion
      (fun t ω ↦ A t ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C t ω) V := by
    refine ⟨isStronglyProgressive_completed hAV.isStronglyProgressive, ae_completion_iff.2 ?_⟩
    filter_upwards [hdrift] with ω h t
    exact (h t).1.2
  refine ⟨⟨_, _, hXt, hIt.integrand, hAt⟩, fun Y hY Y' ↦ ?_⟩
  -- the integral for `P` is a version of the integral for `Q`
  have hYP : Indistinguishable P Y fun t ω ↦ I t ω + finiteVariationIntegral V A t ω :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hX hI hAV (.of_forall fun _ ↦ .of_forall fun _ ↦ rfl)).1 hY
  have hYQ : Indistinguishable Q (fun t ω ↦ girsanovTransform I Z (finiteVariationIntegral V C) t ω +
      finiteVariationIntegral V (fun t ω ↦ A t ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C t ω) t ω) Y := by
    filter_upwards [hQP.ae_le hYP, hdrift] with ω h1 h2 t
    rw [h1 t, (h2 t).2, girsanovTransform]
    ring
  have hiff := isSemimartingaleIntegral_iff_of_decomposition (Y := Y') hcomp.2.1 hXt hIt hAt (.of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
  exact ⟨fun h ↦ (indistinguishable_completion_iff.1 (hiff.1 h)).trans hYQ,
    fun h ↦ hiff.2 (indistinguishable_completion_iff.2 (h.trans hYQ.symm))⟩

end Main

end Kallenberg.Internal.BrownianCalculus
