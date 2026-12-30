/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
import Kallenberg.Internal.PalmMeasures.SignedIntensities
import Kallenberg.Internal.PalmMeasures.SignedAverages
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Kallenberg.Internal.PalmMeasures.StationaryShifts
import Kallenberg.ErgodicTheory.SampleAverages
import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Convex point averages almost surely

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section PointStrong

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
  {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ}

/-- For the almost sure convergence in [kallenberg2021], Theorem 31.6 (ii), let `(ξ, η)` be
stationary, with `0 < ξ̄ < ∞` almost surely, and let `B_0 ⊆ B_1 ⊆ …` be bounded, convex Borel sets
whose inner radius tends to infinity. For bounded measurable `f`, the averages
`(ξ B_n)⁻¹ ∫_{B_n} f(θ_{-x} (ξ, η)) ξ(dx)` converge almost surely to the limit of
`tendstoInMeasure_average_point_condExp`. -/
theorem ae_tendsto_average_point_condExp [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsConvexAveragingSequence B) (hf : Measurable f) {C : ℝ} (hfC : ∀ z, |f z| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨍ x in B n, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω) atTop
      (𝓝 ((modifiedPalmDistribution ξ η P)[f |
        Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) T] (ξ ω, η ω))) := by
  obtain ⟨U, V, hU, hV, hparts⟩ := SignedIntensities.parts hξ hst hpos hf hfC
  have hξstat : IsStationaryRandomMeasure ξ P :=
    { measurable := hξ.measurable
      ae_isBoundedlyFinite := hξ.ae_isBoundedlyFinite
      identDistrib_translate := fun s ↦ by
        simpa only [Measure.translate, add_comm] using
          isTranslationStationary_of_isVAddStationaryPair hst s }
  have hξlim := Kallenberg.ae_tendsto_div_volume_sampleIntensity hξstat hB
  have hUlim := Kallenberg.ae_tendsto_div_volume_sampleIntensity hU hB
  have hVlim := Kallenberg.ae_tendsto_div_volume_sampleIntensity hV hB
  filter_upwards [hparts, hpos, hξ.ae_isBoundedlyFinite, hξlim, hUlim, hVlim] with
    ω hpartsω hposω hbfω hξlimω hUlimω hVlimω
  obtain ⟨hUeq, hVeq, hUtop, hVtop, hparteq⟩ := hpartsω
  have hξlimR : Tendsto (fun n ↦ (ξ ω (B n) / volume (B n)).toReal) atTop
      (𝓝 (sampleIntensity ξ P ω).toReal) :=
    (ENNReal.tendsto_toReal hposω.2.ne).comp hξlimω
  have hUlimR : Tendsto (fun n ↦ (U ω (B n) / volume (B n)).toReal) atTop
      (𝓝 (sampleIntensity U P ω).toReal) :=
    (ENNReal.tendsto_toReal hUtop).comp hUlimω
  have hVlimR : Tendsto (fun n ↦ (V ω (B n) / volume (B n)).toReal) atTop
      (𝓝 (sampleIntensity V P ω).toReal) :=
    (ENNReal.tendsto_toReal hVtop).comp hVlimω
  have hlimR : Tendsto
      (fun n ↦ ((U ω (B n) / volume (B n)).toReal - (V ω (B n) / volume (B n)).toReal) /
        (ξ ω (B n) / volume (B n)).toReal) atTop
      (𝓝 (((sampleIntensity U P ω).toReal - (sampleIntensity V P ω).toReal) /
        (sampleIntensity ξ P ω).toReal)) :=
    (hUlimR.sub hVlimR).div hξlimR (ENNReal.toReal_pos hposω.1.ne' hposω.2.ne).ne'
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      f (Measure.vaddPair (-x) (ξ ω, η ω)) :=
    hf.comp (measurable_vaddPair_neg_of_isBoundedlyFinite hbfω)
  have havg_step (n : ℕ) :
      (⨍ x in B n, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω) =
        ((U ω (B n)).toReal - (V ω (B n)).toReal) / (ξ ω (B n)).toReal := by
    rw [SignedAverages.ratio ((ξ ω).restrict (B n)) hg (fun x ↦ hfC (Measure.vaddPair (-x) (ξ ω, η ω))),
      Measure.restrict_apply_univ]
    have hUval : (∫⁻ x, ENNReal.ofReal (f (Measure.vaddPair (-x) (ξ ω, η ω)))
        ∂((ξ ω).restrict (B n))) = U ω (B n) := by
      rw [hUeq, withDensity_apply _ (hB.measurableSet n)]
    have hVval : (∫⁻ x, ENNReal.ofReal (-f (Measure.vaddPair (-x) (ξ ω, η ω)))
        ∂((ξ ω).restrict (B n))) = V ω (B n) := by
      rw [hVeq, withDensity_apply _ (hB.measurableSet n)]
    rw [hUval, hVval]
  have heq_atTop : (fun n ↦ ⨍ x in B n, f (Measure.vaddPair (-x) (ξ ω, η ω)) ∂ξ ω) =ᶠ[atTop]
      fun n ↦ ((U ω (B n) / volume (B n)).toReal - (V ω (B n) / volume (B n)).toReal) /
        (ξ ω (B n) / volume (B n)).toReal := by
    filter_upwards [Kallenberg.Internal.ErgodicTheory.isConvexAveragingSequence_eventually_volume_real_pos hB] with
      n hvol
    rw [havg_step n]
    rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
    rw [← sub_div]
    exact (div_div_div_cancel_right₀ hvol.ne' _ _).symm
  have hfinal := Tendsto.congr' heq_atTop.symm hlimR
  rwa [hparteq] at hfinal

end PointStrong

end Kallenberg.Internal.PalmMeasures
