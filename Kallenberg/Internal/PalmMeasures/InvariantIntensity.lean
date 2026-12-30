/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.StationaryShifts
public import Kallenberg.ErgodicTheory.InvariantSets
public import Kallenberg.ErgodicTheory.SampleAverages
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Conditioning an equivariant measure on pair events

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`.

Let `(ξ, η)` be a stationary pair, and let `Y = Φ (ξ, η)` be a random measure, where `Φ` commutes
with the shifts. The sample intensity of `Y` is defined with the invariant σ-field of `Y`. It is
also the conditional expectation of the mass of the unit cube given the larger invariant σ-field of
the pair. To prove this, condition the probability on an invariant event of the pair: the pair stays
stationary, and the sample intensity stays the same, since it is the almost sure limit of the
averages of `Y` over balls. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

omit [MeasurableSpace T] in
/-- The first coordinate commutes with the shifts. -/
private theorem fst_vaddPair_eq_translate (x : EuclideanSpace ℝ (Fin d)) (z : Measure (EuclideanSpace ℝ (Fin d)) × T) :
    (Measure.vaddPair x z).1 = z.1.translate x := by
  rw [vaddPair_fst, Measure.translate]
  simp only [add_comm]

/-- If `Φ` commutes with the shifts, then the invariant σ-field of `Φ (ξ, η)` is contained in the
invariant σ-field of the pair. -/
private theorem comap_jointInvariants_le_comap_vaddPairInvariants
    {Φ : Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d))} (hm : Measurable Φ)
    (he : ∀ x z, Φ (Measure.vaddPair x z) = (Φ z).translate x) :
    (MeasurableSpace.jointInvariants (Measure.translate (E := EuclideanSpace ℝ (Fin d)))).comap (fun ω ↦ Φ (ξ ω, η ω)) ≤
      (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω) := by
  rintro _ ⟨V, hV, rfl⟩
  obtain ⟨hVm, hVi⟩ := Kallenberg.Internal.ErgodicTheory.measurableSet_jointInvariants_iff.1 hV
  refine ⟨Φ ⁻¹' V, Kallenberg.Internal.ErgodicTheory.measurableSet_jointInvariants_iff.2 ⟨hm hVm, fun x ↦ ?_⟩, rfl⟩
  ext z
  change Φ (Measure.vaddPair x z) ∈ V ↔ Φ z ∈ V
  rw [he]
  exact Set.ext_iff.1 (hVi x) (Φ z)

/-- The image of a stationary pair by a map that commutes with the shifts is a stationary random
measure, if it is boundedly finite. -/
private theorem isStationaryRandomMeasure_comp (hξ : Measurable ξ) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {Φ : Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d))} (hm : Measurable Φ)
    (he : ∀ x z, Φ (Measure.vaddPair x z) = (Φ z).translate x) (hb : ∀ᵐ ω ∂P, (Φ (ξ ω, η ω)).IsBoundedlyFinite) :
    IsStationaryRandomMeasure (fun ω ↦ Φ (ξ ω, η ω)) P := by
  refine ⟨⟨hm.comp (hξ.prodMk hη), hb⟩, fun s ↦ ?_⟩
  have h := (hst s).comp hm
  simp only [Function.comp_def, he] at h
  exact h

/-- A stationary pair stays stationary if the probability is conditioned on an invariant event of
the pair. -/
private theorem isVAddStationaryPair_cond [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : Measurable ξ) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) {U : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)}
    (hU : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] U) :
    IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η (P[|(fun ω ↦ (ξ ω, η ω)) ⁻¹' U]) := by
  obtain ⟨hUm, hUi⟩ := Kallenberg.Internal.ErgodicTheory.measurableSet_jointInvariants_iff.1 hU
  have hX : Measurable fun ω ↦ (ξ ω, η ω) := hξ.prodMk hη
  intro x
  have hθ : Measurable fun ω ↦ Measure.vaddPair x (ξ ω, η ω) := (measurable_vaddPair_const x).comp hX
  refine ⟨hθ.aemeasurable, hX.aemeasurable, ?_⟩
  ext V hV
  rw [Measure.map_apply hθ hV, Measure.map_apply hX hV, cond_apply (hX hUm), cond_apply (hX hUm)]
  congr 1
  have h1 : (fun ω ↦ (ξ ω, η ω)) ⁻¹' U ∩ (fun ω ↦ Measure.vaddPair x (ξ ω, η ω)) ⁻¹' V =
      (fun ω ↦ Measure.vaddPair x (ξ ω, η ω)) ⁻¹' (U ∩ V) := by
    ext ω
    exact and_congr_left fun _ ↦ (Set.ext_iff.1 (hUi x) (ξ ω, η ω)).symm
  rw [h1]
  exact (hst x).measure_mem_eq (hUm.inter hV)

/-- The sample intensity of `ξ` is measurable for the invariant σ-field of the pair `(ξ, η)`. -/
theorem InvariantIntensity.intensityMeas :
    Measurable[(Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)]
      (sampleIntensity ξ P) :=
  (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
    (comap_jointInvariants_le_comap_vaddPairInvariants (ξ := ξ) (η := η) measurable_fst fst_vaddPair_eq_translate) le_rfl

/-- Let `(ξ, η)` be a stationary pair, and let `Φ` be a measurable map that commutes with the
shifts, such that `Y = Φ (ξ, η)` is almost surely finite on bounded sets. Then `Y` is a stationary
random measure, and its sample intensity is almost surely the conditional expectation of
`Y [0, 1)^d` given the invariant σ-field of the pair. -/
theorem InvariantIntensity.functional [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] [IsProbabilityMeasure P] (hη : Measurable η)
    (hξ : IsRandomMeasure ξ P) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {Φ : Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d))} (hm : Measurable Φ)
    (he : ∀ x z, Φ (Measure.vaddPair x z) = (Φ z).translate x) (hb : ∀ᵐ ω ∂P, (Φ (ξ ω, η ω)).IsBoundedlyFinite) :
    let Y := fun ω ↦ Φ (ξ ω, η ω)
    IsStationaryRandomMeasure Y P ∧ sampleIntensity Y P =ᵐ[P]
      P⁻[fun ω ↦ Y ω (euclideanCube 1) |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] := by
  intro Y
  have hX : Measurable fun ω ↦ (ξ ω, η ω) := hξ.measurable.prodMk hη
  have hY : IsStationaryRandomMeasure Y P := isStationaryRandomMeasure_comp hξ.measurable hη hst hm he hb
  have hJ : (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap (fun ω ↦ (ξ ω, η ω)) ≤ m :=
    (MeasurableSpace.comap_mono (Kallenberg.Internal.ErgodicTheory.jointInvariants_le _)).trans hX.comap_le
  refine ⟨hY, ae_eq_condLExp hJ P _ ((Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity Y P).mono
    (comap_jointInvariants_le_comap_vaddPairInvariants hm he) le_rfl) ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  set A : Set Ω := (fun ω ↦ (ξ ω, η ω)) ⁻¹' U with hA
  rcases eq_or_ne (P A) 0 with h0 | h0
  · rw [setLIntegral_measure_zero _ _ h0, setLIntegral_measure_zero _ _ h0]
  have hprob : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure h0
  have hac : P[|A] ≪ P := cond_absolutelyContinuous
  have hYA : IsStationaryRandomMeasure Y (P[|A]) :=
    isStationaryRandomMeasure_comp hξ.measurable hη (isVAddStationaryPair_cond hξ.measurable hη hst hU) hm he (hac.ae_le hb)
  -- the two sample intensities are limits of the same averages
  have hlim : sampleIntensity Y P =ᵐ[P[|A]] sampleIntensity Y (P[|A]) := by
    filter_upwards [hac.ae_le (Kallenberg.Internal.ErgodicTheory.ae_tendsto_div_volume_sampleIntensity hY
        Kallenberg.Internal.ErgodicTheory.isConvexAveragingSequence_ball),
      Kallenberg.Internal.ErgodicTheory.ae_tendsto_div_volume_sampleIntensity hYA Kallenberg.Internal.ErgodicTheory.isConvexAveragingSequence_ball] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have hint : ∫⁻ ω, sampleIntensity Y P ω ∂P[|A] = ∫⁻ ω, Y ω (euclideanCube 1) ∂P[|A] :=
    (lintegral_congr_ae hlim).trans
      (lintegral_condLExp (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hY.measurable) (P[|A]) _)
  rw [ProbabilityTheory.cond, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul] at hint
  have h := congrArg (P A * ·) hint
  simpa only [ENNReal.mul_inv_cancel_left h0 (measure_ne_top P A)] using h

/-- [kallenberg2021], proof of Lemma 31.7: for a stationary pair, `E(ξ [0,1)^d | 𝓘_{ξ,η}) = ξ̄`
almost surely. The sample intensity is defined with the smaller σ-field `𝓘_ξ`, and it is the same
for the invariant σ-field of the pair. -/
theorem sampleIntensity_ae_eq_condLExp_vaddPairInvariants {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) :
    sampleIntensity ξ P =ᵐ[P] P⁻[fun ω ↦ ξ ω (euclideanCube 1) |
      (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] :=
  (InvariantIntensity.functional hη hξ hst measurable_fst fst_vaddPair_eq_translate hξ.ae_isBoundedlyFinite).2

end Kallenberg.Internal.PalmMeasures
