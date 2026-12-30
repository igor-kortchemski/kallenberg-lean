/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
import Kallenberg.Internal.PalmMeasures.PalmWindow
import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
-- `import all` for the private `isVAddStationaryPair_of_ae_eq`
import all Kallenberg.Internal.PalmMeasures.InvariantAgreement
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Palm tests against an arbitrary probability density

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmVariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

namespace WeightedCampbell

/-- Helper for the proof of [kallenberg2021], Theorem 31.8: the modified Palm distribution of a
stationary pair integrates a measurable function `g ≥ 0` against a probability density `p` as the
expectation over the sample of `ξ̄⁻¹ ∫ p(x) g(θ_{-x} (ξ, η)) ξ(dx)`. -/
theorem lintegral_modifiedPalmDistribution_eq {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} [IsProbabilityMeasure P]
    (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) {p : EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hp : IsWeightFunction p) {g : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂modifiedPalmDistribution ξ η P =
      ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ *
        ∫⁻ x, p x * g (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
  obtain ⟨w, hw_meas, hw_inv, hw_eq_ae, hw_int⟩ := PalmWindow.density hξ hst
  let η' : Ω → T := ((hst 0).aemeasurable_snd.snd).mk η
  have hη'_meas : Measurable η' := ((hst 0).aemeasurable_snd.snd).measurable_mk
  have hη'_ae : η =ᵐ[P] η' := ((hst 0).aemeasurable_snd.snd).ae_eq_mk
  have hst' : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η' P :=
    isVAddStationaryPair_of_ae_eq hst hη'_ae
  have hpalm_eq : palmMeasure ξ η P = palmMeasure ξ η' P := by
    unfold palmMeasure palmMeasureOn
    exact Measure.bind_congr_right (by
      filter_upwards [hη'_ae] with ω hω
      simp only [hω])
  let h : (Measure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun q ↦ (p q.2 : ℝ≥0∞) * (w q.1 * g (Measure.vaddPair (-q.2) (boundedlyFinitePair q.1)))
  have hh : Measurable h := by
    have hp_meas : Measurable fun q : (Measure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d) =>
        (p q.2 : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp (hp.measurable.comp measurable_snd)
    have hw_meas' : Measurable fun q : (Measure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d) =>
        w q.1 := hw_meas.comp measurable_fst
    have hshift : Measurable fun q : (Measure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d) =>
        Measure.vaddPair (-q.2) (boundedlyFinitePair q.1) :=
      measurable_vaddPair_boundedlyFinitePair.comp (measurable_snd.neg.prodMk measurable_fst)
    exact hp_meas.mul (hw_meas'.mul (hg.comp hshift))
  have hmain := lintegral_palmMeasure_vaddPair (d := d) hξ hη'_meas hst' hh
  have hcube : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) := by
    simpa only [Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hborn : ∀ a : EuclideanSpace ℝ (Fin d), ∀ {B : Set (EuclideanSpace ℝ (Fin d))},
      Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  have hL : (∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η' P)) =
      ∫⁻ z, w z * g z ∂(palmMeasure ξ η' P) := by
    apply lintegral_congr_ae
    filter_upwards [ae_isBoundedlyFinite_palmMeasureOn (T := T) hξ hη'_meas hborn hcube] with z hz
    have hinner : (∫⁻ x, h (Measure.vaddPair x z, x) ∂volume) = w z * g z := by
      have hpoint : ∀ x : EuclideanSpace ℝ (Fin d), h (Measure.vaddPair x z, x) =
          (p x : ℝ≥0∞) * (w z * g z) := by
        intro x
        simp only [h]
        have hbf : (Measure.vaddPair x z).1.IsBoundedlyFinite := by
          rw [vaddPair_fst]
          exact isBoundedlyFinite_map_add_left hz x
        rw [boundedlyFinitePair_eq_self hbf, vaddPair_neg x z, hw_inv x z]
      calc
        (∫⁻ x, h (Measure.vaddPair x z, x) ∂volume)
            = ∫⁻ x, (p x : ℝ≥0∞) * (w z * g z) ∂volume := by
                apply lintegral_congr
                intro x
                exact hpoint x
        _ = (∫⁻ x, (p x : ℝ≥0∞) ∂volume) * (w z * g z) :=
              lintegral_mul_const _ (measurable_coe_nnreal_ennreal.comp hp.measurable)
        _ = w z * g z := by rw [hp.lintegral_eq_one, one_mul]
    exact hinner
  have hR : (∫⁻ ω, ∫⁻ x, h ((ξ ω, η' ω), x) ∂(ξ ω) ∂P) =
      ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ *
        ∫⁻ x, p x * g (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hξ.ae_isBoundedlyFinite, hw_eq_ae, hη'_ae] with ω hω hwω hηω
    have hwω' : w (ξ ω, η' ω) = (sampleIntensity ξ P ω)⁻¹ := by
      rw [← hηω]
      exact hwω
    have hinner : (∫⁻ x, h ((ξ ω, η' ω), x) ∂(ξ ω)) =
        (sampleIntensity ξ P ω)⁻¹ *
          ∫⁻ x, p x * g (Measure.vaddPair (-x) (ξ ω, η' ω)) ∂(ξ ω) := by
      have hpoint : ∀ x : EuclideanSpace ℝ (Fin d), h ((ξ ω, η' ω), x) =
          (sampleIntensity ξ P ω)⁻¹ *
            ((p x : ℝ≥0∞) * g (Measure.vaddPair (-x) (ξ ω, η' ω))) := by
        intro x
        simp only [h]
        rw [boundedlyFinitePair_eq_self hω, hwω', mul_left_comm]
      calc
        (∫⁻ x, h ((ξ ω, η' ω), x) ∂(ξ ω))
            = ∫⁻ x, (sampleIntensity ξ P ω)⁻¹ *
                ((p x : ℝ≥0∞) * g (Measure.vaddPair (-x) (ξ ω, η' ω))) ∂(ξ ω) := by
                apply lintegral_congr
                intro x
                exact hpoint x
        _ = (sampleIntensity ξ P ω)⁻¹ *
              ∫⁻ x, (p x : ℝ≥0∞) * g (Measure.vaddPair (-x) (ξ ω, η' ω)) ∂(ξ ω) := by
                apply lintegral_const_mul
                have hshift : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
                    Measure.vaddPair (-x) (ξ ω, η' ω) :=
                  measurable_vaddPair_neg_of_isBoundedlyFinite hω
                exact (measurable_coe_nnreal_ennreal.comp hp.measurable).mul (hg.comp hshift)
    rw [hinner]
    congr 1
    simp only [hηω]
  calc
    ∫⁻ z, g z ∂modifiedPalmDistribution ξ η P
        = ∫⁻ z, w z * g z ∂palmMeasure ξ η P := hw_int g hg
    _ = ∫⁻ z, w z * g z ∂palmMeasure ξ η' P := by rw [hpalm_eq]
    _ = ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η' P) := hL.symm
    _ = ∫⁻ ω, ∫⁻ x, h ((ξ ω, η' ω), x) ∂(ξ ω) ∂P := hmain
    _ = ∫⁻ ω, (sampleIntensity ξ P ω)⁻¹ *
        ∫⁻ x, p x * g (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω ∂P := hR

end WeightedCampbell

end Kallenberg.Internal.PalmMeasures
