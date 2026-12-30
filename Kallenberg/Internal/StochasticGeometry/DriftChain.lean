/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
-- opened for the private lemma `zero_decomposition`
import all Kallenberg.Internal.StochasticGeometry.PositiveMatrix

/-! # Auxiliary results: Variation part of a Stratonovich integral

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.StochasticGeometry

namespace DriftChain

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A continuous semimartingale integral with respect to `Y` admits a canonical decomposition whose
variation part is computed against the variation part of any fixed canonical decomposition of `Y`.
-/
private lemma semimartingaleIntegral_variation_of_decomposition (h𝓕 : 𝓕.IsCompleteFor P)
    {Y M A V I : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P Y M A)
    (hI : IsSemimartingaleIntegral 𝓕 P Y V I) :
    ∃ I' : ℝ≥0 → Ω → ℝ,
      IsContinuousSemimartingaleDecomposition 𝓕 P I I' (finiteVariationIntegral V A) := by
  obtain ⟨M₁, A₁, V', I', hY₁, hI', hAV', hVV', hIind⟩ := hI
  obtain ⟨_, hA₁A⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hY₁ h
  have hF₁ := finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕
    hY₁.adapted_variation hY₁.continuous_variation hY₁.hasLocallyFiniteVariation hAV'
  have hWdec : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ I' t ω + finiteVariationIntegral V' A₁ t ω)
      I' (finiteVariationIntegral V' A₁) :=
    { adapted := hI'.isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted.adapted.add hF₁.1
      isContinuousLocalMartingale := hI'.isContinuousLocalMartingale
      adapted_variation := hF₁.1
      continuous_variation := hF₁.2.1
      zero_variation := hF₁.2.2.1
      hasLocallyFiniteVariation := hF₁.2.2.2
      indistinguishable := Indistinguishable.refl P _ }
  have hIdec₁ : IsContinuousSemimartingaleDecomposition 𝓕 P I I'
      (finiteVariationIntegral V' A₁) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hWdec hIind.symm
      (Indistinguishable.refl P I') (Indistinguishable.refl P _)
  have hV'A : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathVariationMeasure (fun t ↦ A t ω), V s ω = V' s ω := by
    filter_upwards [hVV', hA₁A] with ω hω hAω
    simp only [integratorMeasure] at hω
    have hpath : (fun t ↦ A₁ t ω) = fun t ↦ A t ω := funext hAω
    have hν : pathVariationMeasure (fun t ↦ A t ω) =
        pathVariationMeasure (fun t ↦ A₁ t ω) := by
      simp only [pathVariationMeasure]
      rw [hpath]
    rw [hν]
    exact (ae_add_measure_iff.mp hω).2
  have hVAeq : Indistinguishable P (finiteVariationIntegral V' A)
      (finiteVariationIntegral V A) := by
    filter_upwards [hV'A, h.continuous_variation, h.hasLocallyFiniteVariation] with
      ω hVω hAc hAv
    intro t
    have hrc : IsRightContinuous fun s ↦ A s ω := hAc.isRightContinuous
    have hae : (fun s : ℝ≥0 ↦ V s ω) =ᵐ[
        (pathVariationMeasure (fun s ↦ A s ω)).restrict (Set.Ioc 0 t)]
        (fun s : ℝ≥0 ↦ V' s ω) := ae_restrict_of_ae hVω
    have hpath := pathIntegral_congr_ae (x := fun s ↦ A s ω)
      (v := fun s ↦ V s ω) (w := fun s ↦ V' s ω) hAv hrc hae
    simpa only [finiteVariationIntegral] using hpath.symm
  have hA₁A_fv : Indistinguishable P (finiteVariationIntegral V' A₁)
      (finiteVariationIntegral V' A) :=
    (pathMeasure_congr_of_indistinguishable hA₁A).2.2 V'
  have hFF₁ : Indistinguishable P (finiteVariationIntegral V' A₁)
      (finiteVariationIntegral V A) :=
    Indistinguishable.trans hA₁A_fv hVAeq
  exact ⟨I', IsContinuousSemimartingaleDecomposition.congr h𝓕 hIdec₁
    (Indistinguishable.refl P I) (Indistinguishable.refl P I') hFF₁⟩

/-- A finite sum of continuous semimartingales indexed by a finite set has a canonical decomposition
obtained by summing canonical decompositions of the summands. -/
private lemma finset_sum (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} (s : Finset ι)
    {Y A : ι → ℝ≥0 → Ω → ℝ}
    (h : ∀ i ∈ s, ∃ M, IsContinuousSemimartingaleDecomposition 𝓕 P (Y i) M (A i)) :
    ∃ M, IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ ∑ i ∈ s, Y i t ω) M (fun t ω ↦ ∑ i ∈ s, A i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ ↦ (0 : ℝ), ?_⟩
    simpa using PositiveMatrix.zero_decomposition (P := P) (𝓕 := 𝓕)
  | @insert i s hi ih =>
    obtain ⟨M_i, hM_i⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨M_s, hM_s⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun t ω ↦ M_i t ω + M_s t ω, ?_⟩
    simpa only [Finset.sum_insert hi] using
      IsContinuousSemimartingaleDecomposition.add h𝓕 hM_i hM_s

/-- The variation part of a Stratonovich integral with respect to a continuous semimartingale `Y` is
the sum of its Stieltjes integral against the variation part of `Y` and half the covariation with
`Y`. -/
theorem fisk (h𝓕 : 𝓕.IsCompleteFor P) {Y M A V J Q : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P Y M A)
    (hj : IsStratonovichIntegral 𝓕 P Y V J)
    (hq : IsSemimartingaleCovariation 𝓕 P V Y Q) :
    ∃ L, IsContinuousSemimartingaleDecomposition 𝓕 P J L
      (fun t ω ↦ finiteVariationIntegral V A t ω + Q t ω / 2) := by
  obtain ⟨I, C, hI, hC, hJ⟩ := hj
  obtain ⟨I', hIdec⟩ := semimartingaleIntegral_variation_of_decomposition h𝓕 h hI
  have hYsm : IsContinuousSemimartingale 𝓕 P Y := ⟨M, A, h⟩
  have hVsm : IsContinuousSemimartingale 𝓕 P V := by
    obtain ⟨MV, AV, _, _, hVdec, -, -⟩ := hC
    exact ⟨MV, AV, hVdec⟩
  have hCQ : Indistinguishable P C Q :=
    (exists_isSemimartingaleCovariation_and_unique h𝓕 hVsm hYsm).2 C Q hC hq
  have hCQhalf : Indistinguishable P (fun t ω ↦ C t ω / 2) (fun t ω ↦ Q t ω / 2) := by
    filter_upwards [hCQ] with ω hω t
    rw [hω t]
  have hQhalf_raw : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ (1 / 2 : ℝ) * Q t ω) (fun t ω ↦ (1 / 2 : ℝ) * (0 : ℝ))
      (fun t ω ↦ (1 / 2 : ℝ) * Q t ω) :=
    IsContinuousSemimartingaleDecomposition.const_mul (1 / 2 : ℝ)
      (isContinuousSemimartingaleDecomposition_of_covariation hq)
  have hQhalf : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ Q t ω / 2) (fun _ _ ↦ (0 : ℝ)) (fun t ω ↦ Q t ω / 2) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hQhalf_raw
      (.of_forall fun _ _ ↦ by ring)
      (.of_forall fun _ _ ↦ by ring)
      (.of_forall fun _ _ ↦ by ring)
  have hSum : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ I t ω + Q t ω / 2) (fun t ω ↦ I' t ω + 0)
      (fun t ω ↦ finiteVariationIntegral V A t ω + Q t ω / 2) :=
    IsContinuousSemimartingaleDecomposition.add h𝓕 hIdec hQhalf
  have hJQ : Indistinguishable P J (fun t ω ↦ I t ω + Q t ω / 2) := by
    filter_upwards [hJ, hCQhalf] with ω h1 h2 t
    rw [h1 t, h2 t]
  refine ⟨I', ?_⟩
  exact IsContinuousSemimartingaleDecomposition.congr h𝓕 hSum hJQ.symm
    (.of_forall fun ω t ↦ by simp) (Indistinguishable.refl P _)

/-- A finite sum of continuous semimartingales has a canonical decomposition obtained by summing
canonical decompositions of the summands. -/
theorem sum (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {Y A : Fin n → ℝ≥0 → Ω → ℝ}
    (h : ∀ i, ∃ M, IsContinuousSemimartingaleDecomposition 𝓕 P (Y i) M (A i)) :
    ∃ M, IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ ∑ i, Y i t ω) M (fun t ω ↦ ∑ i, A i t ω) := by
  classical
  simpa using finset_sum h𝓕 Finset.univ (fun i _ ↦ h i)

end DriftChain

end Kallenberg.Internal.StochasticGeometry
