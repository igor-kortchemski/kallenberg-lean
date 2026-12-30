/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.AverageKernels
public import Kallenberg.Internal.PalmMeasures.InvariantIntensity
import Kallenberg.Internal.Exchangeability.SecondMomentTightness
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Agreement on exact invariant events

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.ModifiedPalmLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- Changing the mark on a null set preserves stationarity of the pair. -/
private theorem isVAddStationaryPair_of_ae_eq [AddAction (EuclideanSpace ℝ (Fin d)) T]
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) {η₀ : Ω → T}
    (hη : η =ᵐ[P] η₀) :
    IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η₀ P := by
  intro x
  have h1 : (fun ω ↦ Measure.vaddPair x (ξ ω, η ω)) =ᵐ[P]
      (fun ω ↦ Measure.vaddPair x (ξ ω, η₀ ω)) := by
    filter_upwards [hη] with ω hω
    rw [hω]
  have h2 : (fun ω ↦ (ξ ω, η ω)) =ᵐ[P] (fun ω ↦ (ξ ω, η₀ ω)) := by
    filter_upwards [hη] with ω hω
    rw [hω]
  have h3 : IdentDistrib (fun ω ↦ Measure.vaddPair x (ξ ω, η₀ ω))
      (fun ω ↦ (ξ ω, η ω)) P P :=
    (IdentDistrib.of_ae_eq (hst x).aemeasurable_fst h1).symm.trans (hst x)
  exact h3.trans (IdentDistrib.of_ae_eq (hst x).aemeasurable_snd h2)

/-- For a measurable mark, the modified Palm distribution agrees with the law of the pair on the
invariant σ-field of the pair. -/
private theorem apply_of_measurable_mark [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {I : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)}
    (hI : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] I) :
    modifiedPalmDistribution ξ η P I = P.map (fun ω ↦ (ξ ω, η ω)) I := by
  let z : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T := fun ω ↦ (ξ ω, η ω)
  have hz : Measurable z := hξ.measurable.prodMk hη
  obtain ⟨hIm, hIinv⟩ := Kallenberg.measurableSet_jointInvariants_iff.mp hI
  let ind : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞ := I.indicator 1
  have hind : Measurable ind := measurable_const.indicator hIm
  let s : Ω → ℝ≥0∞ := sampleIntensity ξ P
  have hstep1 : modifiedPalmDistribution ξ η P I =
      ∫⁻ ω, (s ω)⁻¹ * ∫⁻ x in Kallenberg.euclideanCube 1, ind (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
    rw [← lintegral_indicator_one (μ := modifiedPalmDistribution ξ η P) hIm]
    simpa only [s, ind] using lintegral_modifiedPalmDistribution (d := d) hξ hη.aemeasurable hind
  have hinner : ∀ᵐ ω ∂P,
      ∫⁻ x in Kallenberg.euclideanCube 1, ind (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω =
        ind (z ω) * ξ ω (Kallenberg.euclideanCube 1) := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ ind (Measure.vaddPair (-x) (ξ ω, η ω))) =
        fun _ : EuclideanSpace ℝ (Fin d) ↦ ind (z ω) := by
      funext x
      have hx := Set.ext_iff.1 (hIinv (-x)) (ξ ω, η ω)
      by_cases hmem : (ξ ω, η ω) ∈ I
      · have hmem' : Measure.vaddPair (-x) (ξ ω, η ω) ∈ I := hx.mpr hmem
        simp [ind, z, hmem, hmem']
      · have hmem' : Measure.vaddPair (-x) (ξ ω, η ω) ∉ I := fun h ↦ hmem (hx.mp h)
        simp [ind, z, hmem, hmem']
    rw [hcongr]
    exact setLIntegral_const _ _
  have hstep2 : modifiedPalmDistribution ξ η P I =
      ∫⁻ ω, (s ω)⁻¹ * (ind (z ω) * ξ ω (Kallenberg.euclideanCube 1)) ∂P := by
    rw [hstep1]
    refine lintegral_congr_ae (hinner.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω]
  let w : Ω → ℝ≥0∞ := fun ω ↦ ind (z ω) * (s ω)⁻¹
  have h𝓕le : (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z ≤ m :=
    (MeasurableSpace.comap_mono (Kallenberg.Internal.ErgodicTheory.jointInvariants_le
      (Measure.vaddPair : EuclideanSpace ℝ (Fin d) →
        Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d)) × T))).trans hz.comap_le
  have hfz_meas : Measurable[(Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z] (fun ω ↦ ind (z ω)) := by
    have hpre : MeasurableSet[(Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z] (z ⁻¹' I) := ⟨I, hI, rfl⟩
    have hEq : (fun ω ↦ ind (z ω)) = (z ⁻¹' I).indicator (1 : Ω → ℝ≥0∞) := by
      funext ω
      by_cases hω : ω ∈ z ⁻¹' I
      · have hω' : z ω ∈ I := hω
        simp [ind, Set.indicator, hω, hω']
      · have hω' : z ω ∉ I := fun h ↦ hω h
        simp [ind, Set.indicator, hω, hω']
    rw [hEq]
    exact measurable_const.indicator hpre
  have hw_meas : Measurable[(Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z] w :=
    hfz_meas.mul (measurable_inv.comp Kallenberg.Internal.PalmMeasures.InvariantIntensity.intensityMeas)
  have hcube_meas : Measurable (fun ω ↦ ξ ω (Kallenberg.euclideanCube 1)) :=
    (Measure.measurable_coe
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)).comp hξ.measurable
  have hcond : ∫⁻ ω, w ω * ξ ω (Kallenberg.euclideanCube 1) ∂P =
      ∫⁻ ω, w ω * P⁻[fun ω ↦ ξ ω (Kallenberg.euclideanCube 1) |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z] ω ∂P :=
    (Kallenberg.Internal.Exchangeability.lintegral_mul_condLExp h𝓕le P hcube_meas hw_meas).symm
  have hs : s =ᵐ[P] P⁻[fun ω ↦ ξ ω (Kallenberg.euclideanCube 1) |
      (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z] := by
    simpa only [s, z] using sampleIntensity_ae_eq_condLExp_vaddPairInvariants (d := d) hξ hη hst
  have hcond2 : ∫⁻ ω, w ω * P⁻[fun ω ↦ ξ ω (Kallenberg.euclideanCube 1) |
        (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z] ω ∂P =
      ∫⁻ ω, w ω * s ω ∂P := by
    refine lintegral_congr_ae (hs.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω]
  have hcancel : ∫⁻ ω, w ω * s ω ∂P = ∫⁻ ω, ind (z ω) ∂P := by
    refine lintegral_congr_ae (hpos.mono fun ω hω ↦ ?_)
    have hs0 : s ω ≠ 0 := hω.1.ne'
    have hstop : s ω ≠ ⊤ := hω.2.ne
    calc
      w ω * s ω = ind (z ω) * ((s ω)⁻¹ * s ω) := by simp only [w, mul_assoc]
      _ = ind (z ω) * 1 := by rw [ENNReal.inv_mul_cancel hs0 hstop]
      _ = ind (z ω) := by rw [mul_one]
  have hmap_apply : ∫⁻ ω, ind (z ω) ∂P = P.map z I := by
    rw [← lintegral_indicator_one (μ := P.map z) hIm]
    exact (lintegral_map hind hz).symm
  have hstep2' : ∫⁻ ω, (s ω)⁻¹ * (ind (z ω) * ξ ω (Kallenberg.euclideanCube 1)) ∂P =
      ∫⁻ ω, w ω * ξ ω (Kallenberg.euclideanCube 1) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    simp only [w]
    rw [mul_left_comm ((s ω)⁻¹) (ind (z ω)) (ξ ω (Kallenberg.euclideanCube 1))]
    rw [mul_assoc]
  calc
    modifiedPalmDistribution ξ η P I
        = ∫⁻ ω, w ω * ξ ω (Kallenberg.euclideanCube 1) ∂P := by
            rw [hstep2]
            exact hstep2'
    _ = ∫⁻ ω, w ω * P⁻[fun ω ↦ ξ ω (Kallenberg.euclideanCube 1) |
          (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T).comap z] ω ∂P := hcond
    _ = ∫⁻ ω, w ω * s ω ∂P := hcond2
    _ = ∫⁻ ω, ind (z ω) ∂P := hcancel
    _ = P.map z I := hmap_apply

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
  have hη : AEMeasurable η P := (hst 0).aemeasurable_snd.snd
  let η₀ : Ω → T := hη.mk η
  have hη_eq : η =ᵐ[P] η₀ := hη.ae_eq_mk
  have hst₀ : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η₀ P :=
    isVAddStationaryPair_of_ae_eq hst hη_eq
  have hμ : modifiedPalmDistribution ξ η P = modifiedPalmDistribution ξ η₀ P := by
    refine Measure.bind_congr_right ?_
    filter_upwards [hη_eq] with ω hω
    rw [hω]
  have hmap : P.map (fun ω ↦ (ξ ω, η ω)) = P.map (fun ω ↦ (ξ ω, η₀ ω)) := by
    refine Measure.map_congr ?_
    filter_upwards [hη_eq] with ω hω
    rw [hω]
  rw [hμ, hmap]
  exact apply_of_measurable_mark hξ hη.measurable_mk hst₀ hpos hI

/-- [kallenberg2021], proof of Lemma 31.7: almost sure statements measurable for the invariant
σ-field of the pair hold almost everywhere under the modified Palm distribution if and only if
they hold almost everywhere under the law of `(ξ, η)`. -/
theorem InvariantAgreement.events [IsProbabilityMeasure P]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    (hξ : IsRandomMeasure ξ P) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞)
    {q : Measure (EuclideanSpace ℝ (Fin d)) × T → Prop}
    (hq : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] {z | q z}) :
    (∀ᵐ z ∂modifiedPalmDistribution ξ η P, q z) ↔ ∀ᵐ ω ∂P, q (ξ ω, η ω) := by
  have hpair : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P := (hst 0).aemeasurable_snd
  have hq_inv : MeasurableSet[Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] {z | ¬ q z} := by
    simpa only [Set.compl_ofPred] using hq.compl
  have hq_meas : MeasurableSet {z : Measure (EuclideanSpace ℝ (Fin d)) × T | ¬ q z} :=
    (Kallenberg.measurableSet_jointInvariants_iff.mp hq_inv).1
  rw [ae_iff, modifiedPalmDistribution_apply_of_measurableSet_vaddPairInvariants hξ hst hpos hq_inv,
    Measure.map_apply_of_aemeasurable hpair hq_meas]
  rfl

end Kallenberg.Internal.PalmMeasures
