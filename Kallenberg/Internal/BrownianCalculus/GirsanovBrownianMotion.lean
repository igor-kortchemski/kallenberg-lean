/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovSemimartingales
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.BrownianCalculus.LevyBrownianCriterion
public import Kallenberg.Internal.BrownianCalculus.Completion

/-! # Auxiliary results

The transform of a Brownian motion is a Brownian motion, complete filtration.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.StochasticCalculus
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

local instance girsanovProbabilityMeasureCompletion {Ω : Type*} {m : MeasurableSpace Ω}
    (Q : Measure Ω) [IsProbabilityMeasure Q] : IsProbabilityMeasure Q.completion :=
  ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩

section CompletedFiltrationDescent

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}

/-- Independence of two σ-fields is unchanged by completing the measure. -/
private theorem indep_completion_iff {A B : MeasurableSpace Ω} :
    Indep A B Q.completion ↔ Indep A B Q := by
  constructor
  · intro h
    refine (Indep_iff _ _ _).2 fun a b ha hb => ?_
    exact (Indep_iff _ _ _).1 h a b ha hb
  · intro h
    refine (Indep_iff _ _ _).2 fun a b ha hb => ?_
    exact (Indep_iff _ _ _).1 h a b ha hb

/-- If `B` is adapted to `𝓕` and is an `𝓕.completed Q`-Brownian motion for `Q.completion`, then
`B` is an `𝓕`-Brownian motion for `Q`. -/
theorem isFiltrationBrownianVec_of_completed {𝓕 : Filtration ℝ≥0 m} [IsProbabilityMeasure Q]
    {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hadapt : Adapted 𝓕 B)
    (hB : IsFiltrationBrownianVec (𝓕.completed Q) Q.completion B) :
    IsFiltrationBrownianVec 𝓕 Q B := by
  refine ⟨isBrownianVec_of_completion hB.isBrownianVec, ?_⟩
  refine ⟨hadapt, fun s => ?_⟩
  have hle : 𝓕 s ≤ (𝓕.completed Q) s := Q.le_completionWithin (𝓕 s) (𝓕.le s)
  have hind := indep_of_indep_of_le_right (hB.hasIndepFutureIncrements.indep s) hle
  exact (indep_completion_iff (Q := Q)).1 hind

end CompletedFiltrationDescent

section GirsanovBrownian

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], after Proposition 19.21: if `B` is an `𝓕`-Brownian motion in `ℝ^d` for `P`,
then the process `B̃`, with coordinates `B^i - Z⁻¹ · [B^i, Z]`, is an `𝓕`-Brownian motion for `Q`.
Here `C i = [B^i, Z]` is computed for `P`. -/
theorem isFiltrationBrownianVec_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P)
    (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B)
    {C : Fin d → ℝ≥0 → Ω → ℝ} (hC : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) Z (C i)) :
    IsFiltrationBrownianVec 𝓕 Q fun t ω ↦
      WithLp.toLp 2 fun i ↦ girsanovTransform (fun t ω ↦ B t ω i) Z (C i) t ω := by
  let Bi : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ B t ω i
  let Bt : Fin d → ℝ≥0 → Ω → ℝ :=
    fun i t ω ↦ girsanovTransform (Bi i) Z (C i) t ω
  let Btilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ WithLp.toLp 2 fun i ↦ Bt i t ω
  change IsFiltrationBrownianVec 𝓕 Q Btilde
  have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
  have hBi_clm : ∀ i, IsContinuousLocalMartingale 𝓕 P (Bi i) :=
    fun i ↦ (isContinuousLocalMartingale_euclidean_iff h𝓕).1
      hiso.isContinuousLocalMartingale i
  have hCovP : ∀ i j, IsCovariation 𝓕 P (Bi i) (Bi j)
      (fun t _ ↦ if i = j then (t : ℝ) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa using hiso.isCovariation_self i
    · simpa [hij] using hiso.isCovariation_of_ne i j hij
  have hBt_clmQ : ∀ i, IsContinuousLocalMartingale 𝓕 Q (Bt i) :=
    fun i ↦ isContinuousLocalMartingale_girsanovTransform h𝓕 hZ hZc (hBi_clm i) (hC i)
  have hcomp :=
    isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeGirBMCompletedRightContinuous : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have hBt_clmG : ∀ i, IsContinuousLocalMartingale (𝓕.completed Q) Q.completion (Bt i) :=
    fun i ↦ (hcomp.2.2 (Bt i)).1 (hBt_clmQ i)
  have hBtilde_clmG : IsContinuousLocalMartingale (𝓕.completed Q) Q.completion Btilde :=
    (isContinuousLocalMartingale_euclidean_iff hcomp.2.1).2 hBt_clmG
  have hBi_decP : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (Bi i) (Bi i) 0 := by
    intro i
    refine
      { adapted := (hBi_clm i).stronglyAdapted.adapted
        isContinuousLocalMartingale := hBi_clm i
        adapted_variation := adapted_const 𝓕 (0 : ℝ)
        continuous_variation := .of_forall fun _ ↦ continuous_const
        zero_variation := .of_forall fun _ ↦ rfl
        hasLocallyFiniteVariation := .of_forall fun _ ↦
          locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ)
        indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hBi_decQ : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 Q (Bi i) (Bt i)
      (fun t ω ↦ 0 + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (C i) t ω) :=
    fun i ↦ isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc
      (hBi_decP i) (hC i)
  have hBi_decG : ∀ i, IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion
      (Bi i) (Bt i) (fun t ω ↦ 0 + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (C i) t ω) :=
    fun i ↦ isContinuousSemimartingaleDecomposition_completed (Q := Q) (hBi_decQ i)
  have hcovG : ∀ i j, IsCovariation (𝓕.completed Q) Q.completion (Bt i) (Bt j)
      (fun t _ ↦ if i = j then (t : ℝ) else 0) := by
    intro i j
    let Cij : ℝ≥0 → Ω → ℝ := fun t _ ↦ if i = j then (t : ℝ) else 0
    have hsemP : IsSemimartingaleCovariation 𝓕 P (Bi i) (Bi j) Cij :=
      (isSemimartingaleCovariation_iff h𝓕 (hBi_decP i) (hBi_decP j) Cij).2 (hCovP i j)
    have hsemG : IsSemimartingaleCovariation (𝓕.completed Q) Q.completion (Bi i) (Bi j) Cij :=
      (isSemimartingaleCovariation_completed_iff_indistinguishable h𝓕 hZ hZc hsemP Cij).2
        (Indistinguishable.refl Q Cij)
    exact (isSemimartingaleCovariation_iff hcomp.2.1 (hBi_decG i) (hBi_decG j) Cij).1 hsemG
  have hB0P : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (hB.isBrownianVec.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    exact PiLp.ext fun i ↦ hω i
  have hBt0P : ∀ᵐ ω ∂P, ∀ i, Bt i 0 ω = 0 := by
    filter_upwards [hB0P] with ω h0
    intro i
    have hint : finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (C i) 0 ω = 0 :=
      pathIntegral_zero_time _ _
    simp [Bt, Bi, girsanovTransform, hint, h0]
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  have hBt0Q : ∀ᵐ ω ∂Q, ∀ i, Bt i 0 ω = 0 := hQP.ae_le hBt0P
  have hBtilde0Q : ∀ᵐ ω ∂Q, Btilde 0 ω = 0 := by
    filter_upwards [hBt0Q] with ω hω
    exact PiLp.ext fun i ↦ by simp [Btilde, hω i]
  have hBtilde0G : ∀ᵐ ω ∂Q.completion, Btilde 0 ω = 0 :=
    (ae_completion_iff (Q := Q)).2 hBtilde0Q
  have hBtildeG : IsFiltrationBrownianVec (𝓕.completed Q) Q.completion Btilde :=
    (isFiltrationBrownianVec_iff_isCovariation hcomp.2.1 hBtilde_clmG.continuous hBtilde0G).2
      ⟨hBtilde_clmG.toIsLocalMartingale, hcovG⟩
  have hBtilde_ad : Adapted 𝓕 Btilde := by
    intro t
    have hcoord : Measurable[𝓕 t] (fun ω (i : Fin d) ↦ Bt i t ω) :=
      (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d ↦ ℝ) (𝓕 t) (fun _ ↦ inferInstance)
        (fun ω (i : Fin d) ↦ Bt i t ω)).mpr fun i ↦ ((hBt_clmQ i).stronglyAdapted t).measurable
    have hvec : Measurable[𝓕 t]
        (fun ω ↦ WithLp.toLp 2 fun i ↦ Bt i t ω) :=
      (WithLp.measurable_toLp (p := 2) (Fin d → ℝ)).comp hcoord
    simpa only [Btilde] using hvec
  exact isFiltrationBrownianVec_of_completed hBtilde_ad hBtildeG

end GirsanovBrownian

end Kallenberg.Internal.BrownianCalculus
