/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.ContinuousIntegralAgreement
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation

/-! # Agreement with the covariation of Chapter 18

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.OptionalCovariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] in
/-- A continuous process is indistinguishable from its process of left limits. -/
private lemma indistinguishable_leftLimProcess_of_continuous {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    Indistinguishable P (leftLimProcess X) X := by
  filter_upwards [hX] with ω hω t
  exact (hω.continuousAt.continuousWithinAt).leftLim_eq

/-- For continuous semi-martingales, any optional covariation is indistinguishable from any
semi-martingale covariation. -/
private lemma indistinguishable_of_isOptionalCovariation_of_isSemimartingaleCovariation
    (h𝓕 : 𝓕.IsCompleteFor P) {X Y C C' : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y)
    (hC : IsOptionalCovariation 𝓕 P X Y C)
    (hC' : IsSemimartingaleCovariation 𝓕 P X Y C') :
    Indistinguishable P C C' := by
  have hXcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω :=
    ((isContinuousSemimartingale_iff_isSemimartingale h𝓕).1 hX).2
  have hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω :=
    ((isContinuousSemimartingale_iff_isSemimartingale h𝓕).1 hY).2
  obtain ⟨I, J, hI20, hJ20, hCIJ⟩ := hC
  have hI18left : IsSemimartingaleIntegral 𝓕 P Y (leftLimProcess X) I :=
    (isPredictableIntegral_iff_isSemimartingaleIntegral h𝓕 hY hI20.1 I).1 hI20
  have hJ18left : IsSemimartingaleIntegral 𝓕 P X (leftLimProcess Y) J :=
    (isPredictableIntegral_iff_isSemimartingaleIntegral h𝓕 hX hJ20.1 J).1 hJ20
  have hleftX : Indistinguishable P (leftLimProcess X) X :=
    indistinguishable_leftLimProcess_of_continuous hXcont
  have hleftY : Indistinguishable P (leftLimProcess Y) Y :=
    indistinguishable_leftLimProcess_of_continuous hYcont
  obtain ⟨MY, AY, hYdec⟩ := hY
  have hI18 : IsSemimartingaleIntegral 𝓕 P Y X I :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hYdec hI18left
      (by
        filter_upwards [hleftX] with ω hω
        exact ae_of_all _ fun s ↦ hω s)
  obtain ⟨MX, AX, hXdec⟩ := hX
  have hJ18 : IsSemimartingaleIntegral 𝓕 P X Y J :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hXdec hJ18left
      (by
        filter_upwards [hleftY] with ω hω
        exact ae_of_all _ fun s ↦ hω s)
  have hparts := (integration_by_parts h𝓕 hI18 hJ18 hC').1
  filter_upwards [hCIJ, hparts] with ω h1 h2 t
  rw [h1 t, h2 t]
  ring

/-- [kallenberg2021], Theorem 20.6: for continuous semi-martingales, the covariation of
Theorem 20.6 is the one of Chapter 18: the two relations are the same. -/
theorem isOptionalCovariation_iff_isSemimartingaleCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y) (C : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P X Y C ↔ IsSemimartingaleCovariation 𝓕 P X Y C := by
  have hXsm : IsSemimartingale 𝓕 P X :=
    ((isContinuousSemimartingale_iff_isSemimartingale h𝓕).1 hX).1
  have hYsm : IsSemimartingale 𝓕 P Y :=
    ((isContinuousSemimartingale_iff_isSemimartingale h𝓕).1 hY).1
  constructor
  · intro hC
    obtain ⟨C', hC'⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hX hY).1
    have hCC' := indistinguishable_of_isOptionalCovariation_of_isSemimartingaleCovariation
      h𝓕 hX hY hC hC'
    exact isSemimartingaleCovariation_congr h𝓕 hC' (.refl P X) (.refl P Y) hCC'.symm
  · intro hC
    obtain ⟨C', hC'⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hXsm hYsm).1
    have hC'C := indistinguishable_of_isOptionalCovariation_of_isSemimartingaleCovariation
      h𝓕 hX hY hC' hC
    exact IsOptionalCovariation.congr h𝓕 hC' (.refl P X) (.refl P Y) hC'C

end Kallenberg.Internal.Semimartingales
