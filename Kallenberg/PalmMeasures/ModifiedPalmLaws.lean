/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.AverageKernels
public import Kallenberg.Internal.PalmMeasures.ConditionalMap
public import Kallenberg.Internal.PalmMeasures.InvariantAgreement
public import Kallenberg.Internal.PalmMeasures.InvariantIntensity
public import Kallenberg.Internal.PalmMeasures.PairFlow
public import Kallenberg.Internal.PalmMeasures.PalmConditioning
public import Kallenberg.Internal.PalmMeasures.PalmMass
public import Kallenberg.Internal.PalmMeasures.PalmWindow

/-! # Invariant events, the sample intensity and modified Palm distributions

[kallenberg2021], 31.6 to 31.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- Check of `Measure.vaddPairInvariants`: its sets are the measurable sets of pairs that are
exactly invariant under all the shifts. -/
theorem measurableSet_vaddPairInvariants_iff [AddAction (EuclideanSpace ℝ (Fin d)) T] {I : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} :
    MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] I ↔
      MeasurableSet I ∧ ∀ x : EuclideanSpace ℝ (Fin d), Measure.vaddPair x ⁻¹' I = I := by
  exact Kallenberg.Internal.PalmMeasures.measurableSet_vaddPairInvariants_iff

/-- [kallenberg2021], proof of Lemma 31.7: for a stationary pair, `E(ξ [0,1)^d | 𝓘_{ξ,η}) = ξ̄`
almost surely. The sample intensity is defined with the smaller σ-field `𝓘_ξ`, and it is the same
for the invariant σ-field of the pair. -/
theorem sampleIntensity_ae_eq_condLExp_vaddPairInvariants [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) :
    sampleIntensity ξ P =ᵐ[P] P⁻[fun ω ↦ ξ ω (euclideanCube 1) |
      (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] := by
  exact Kallenberg.Internal.PalmMeasures.sampleIntensity_ae_eq_condLExp_vaddPairInvariants hξ hη hst

/-- [kallenberg2021], before Theorem 31.6: if the law of `ξ` is ergodic, then `ξ̄ = E ξ [0,1)^d`
almost surely. -/
theorem sampleIntensity_ae_eq_lintegral_of_ergodicFamily [IsProbabilityMeasure P] (hξ : Measurable ξ)
    (herg : ErgodicFamily (Measure.translate (E := EuclideanSpace ℝ (Fin d))) (P.map ξ)) :
    sampleIntensity ξ P =ᵐ[P] fun _ ↦ ∫⁻ ω, ξ ω (euclideanCube 1) ∂P := by
  exact Kallenberg.Internal.PalmMeasures.sampleIntensity_ae_eq_lintegral_of_ergodicFamily hξ herg

/-- [kallenberg2021], before Theorem 31.6, the definition of the modified Palm distribution:
`Ē f = E ξ̄⁻¹ ∫_{[0,1)^d} f(θ_{-x} (ξ, η)) ξ(dx)` for measurable `f ≥ 0`. -/
theorem lintegral_modifiedPalmDistribution [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(modifiedPalmDistribution ξ η P) =
      ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ * ∫⁻ x in euclideanCube 1, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_modifiedPalmDistribution hξ hη hf

/-- The mass of the modified Palm distribution is `P {0 < ξ̄ < ∞}`. So, for a probability measure
`P`, it is a probability measure in the case considered by the book, and only then. -/
theorem modifiedPalmDistribution_univ [IsFiniteMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) :
    modifiedPalmDistribution ξ η P Set.univ = P {ω | 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞} := by
  exact Kallenberg.Internal.PalmMeasures.modifiedPalmDistribution_univ hξ hη

/-- For a stationary pair, the cube in the definition of the modified Palm distribution can be
replaced by any measurable set `B` of finite positive volume, with the factor `1 / λ^d B`. -/
theorem modifiedPalmDistribution_eq_inv_volume_smul_bind [IsFiniteMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hB₀ : volume B ≠ 0) (hB₁ : volume B ≠ ∞) :
    modifiedPalmDistribution ξ η P = (volume B)⁻¹ • P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
      ((ξ ω).restrict B).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω) := by
  exact Kallenberg.Internal.PalmMeasures.modifiedPalmDistribution_eq_inv_volume_smul_bind hξ hst hB hB₀ hB₁

/-- In the setting before Theorem 31.6 of [kallenberg2021], if the sample intensity is almost surely
constant, then the modified Palm distribution is the Palm distribution, that is, the Palm measure
divided by its mass. By `sampleIntensity_ae_eq_lintegral_of_ergodicFamily` this applies to an
ergodic `ξ`. If the constant is `0` or `∞`, both sides are `0` in Lean. -/
theorem modifiedPalmDistribution_eq_palmDistribution_of_ae_eq_const [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) {c : ℝ≥0∞}
    (hc : sampleIntensity ξ P =ᵐ[P] fun _ ↦ c) :
    modifiedPalmDistribution ξ η P = palmDistribution ξ η P := by
  exact Kallenberg.Internal.PalmMeasures.modifiedPalmDistribution_eq_palmDistribution_of_ae_eq_const hξ hη hc

/-- [kallenberg2021], proof of Lemma 31.7: for a stationary pair with `0 < ξ̄ < ∞` almost surely,
the modified Palm distribution is equal to the law of `(ξ, η)` on the invariant σ-field of the pair.
So two functions that are measurable for this σ-field and agree almost everywhere for one of the two
laws agree almost everywhere for the other. The limits in 31.6 use this. -/
theorem modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {I : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)}
    (hI : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] I) :
    modifiedPalmDistribution ξ η P I = P.map (fun ω ↦ (ξ ω, η ω)) I := by
  exact Kallenberg.Internal.PalmMeasures.modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants hξ hst hpos hI

/-- The conditional expectation in the limit of [kallenberg2021], Theorem 31.6 (ii), can be written
in terms of the stationary pair `(ξ, η)`, where `ξ` is a random measure, `η` is measurable, and the
sample intensity `ξ̄` is almost surely positive and finite. For measurable `f` with values in
`[0, ∞]`, its conditional expectation under the modified Palm distribution given the invariant
σ-field, evaluated at `(ξ, η)`, is almost surely
`E(∫_{[0,1)^d} f(θ_{-x} (ξ, η)) ξ(dx) | 𝓘_{ξ,η}) / ξ̄`. -/
theorem condLExp_modifiedPalmDistribution_ae_eq_div_sampleIntensity [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    (fun ω ↦ (modifiedPalmDistribution ξ η P)⁻[f |
      Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω)) =ᵐ[P]
      fun ω ↦ P⁻[fun ω ↦ ∫⁻ x in euclideanCube 1, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] ω /
          sampleIntensity ξ P ω := by
  exact Kallenberg.Internal.PalmMeasures.condLExp_modifiedPalmDistribution_ae_eq_div_sampleIntensity hξ hη hst hpos hf

/-- The limit in 31.6 (i), read under the law of `(ξ, η)`. The conditional expectation of `f` for
the law of `(ξ, η)`, given the invariant σ-field, taken at `(ξ, η)`, is almost surely
`E(f(ξ, η) | 𝓘_{ξ,η})`. -/
theorem condExp_map_vaddPairInvariants_ae_eq_condExp_comap [AddAction (EuclideanSpace ℝ (Fin d)) T]
    (hξ : Measurable ξ) (hη : Measurable η) {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}
    (hf : AEStronglyMeasurable f (P.map fun ω ↦ (ξ ω, η ω))) :
    (fun ω ↦ (P.map fun ω ↦ (ξ ω, η ω))[f |
      Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω)) =ᵐ[P]
      P[fun ω ↦ f (ξ ω, η ω) |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] := by
  exact Kallenberg.Internal.PalmMeasures.condExp_map_vaddPairInvariants_ae_eq_condExp_comap hξ hη hf

/-- Check of `IsModifiedPalmVersion`: under the hypotheses of 31.6, the space of a modified Palm
version is a probability space. -/
theorem isProbabilityMeasure_of_isModifiedPalmVersion [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}
    (hver : IsModifiedPalmVersion ξ' η' P' ξ η P) : IsProbabilityMeasure P' := by
  exact Kallenberg.Internal.PalmMeasures.isProbabilityMeasure_of_isModifiedPalmVersion hξ hη hpos hver

/-- [kallenberg2021], before Theorem 31.8, the definition of the averaged law for a measure `μ`: the
integral of a measurable `f ≥ 0` is `E ‖μ‖⁻¹ ∫ f(θ_x (ξ, η)) μ(dx)`. -/
theorem lintegral_shiftAveragedLaw [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(shiftAveragedLaw μ ξ η P) = ∫⁻ ω, (μ Set.univ)⁻¹ * ∫⁻ x, f (Measure.vaddPair x (ξ ω, η ω)) ∂μ ∂P := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_shiftAveragedLaw hξ hη hf

/-- In the setting before Theorem 31.8 of [kallenberg2021], for a measurable weight `p` the integral
of a measurable `f ≥ 0` against the averaged law is `E (ξ p)⁻¹ ∫ f(θ_{-x} (ξ, η)) p(x) ξ(dx)`. -/
theorem lintegral_pointAveragedLaw [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {p : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hp : Measurable p) (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(pointAveragedLaw p ξ η P) =
      ∫⁻ ω, (∫⁻ x, p x ∂ξ ω)⁻¹ * ∫⁻ x, p x * f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
  exact Kallenberg.Internal.PalmMeasures.lintegral_pointAveragedLaw hp hξ hη hf

/-- [kallenberg2021], before Theorem 31.8: the averaged law for a weight `p` can be defective: its
mass is `P {0 < ξ p < ∞}`. -/
theorem pointAveragedLaw_univ [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {p : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hp : Measurable p) (hξ : IsRandomMeasure ξ P) (hη : AEMeasurable η P) :
    pointAveragedLaw p ξ η P Set.univ = P {ω | 0 < ∫⁻ x, p x ∂ξ ω ∧ ∫⁻ x, p x ∂ξ ω < ∞} := by
  exact Kallenberg.Internal.PalmMeasures.pointAveragedLaw_univ hp hξ hη

end Checks

end Kallenberg
