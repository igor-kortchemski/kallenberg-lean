/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.SigmaFiniteCycleDuality

/-! # Auxiliary results: Time-cycle duality for probability measures

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {T : Type*} [MeasurableSpace T] [AddAction ℝ T]

private lemma ae_eq_top_of_isTimeStationaryLaw {Q : Measure (Measure ℝ × T)} [IsFiniteMeasure Q]
    (hQ : IsTimeStationaryLaw Q) (hne : ∀ᵐ z ∂Q, z.1 ≠ 0) :
    ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞ := by
  have hzero := ae_ne_zero_iff_apply_half_line_eq_top_real (P := Q) (isTranslationStationary_of_isVAddStationaryPair hQ.isStationary)
  filter_upwards [hzero, hQ.ae_isBoundedlyFinite, hne] with z hz hbf hzne
  exact ⟨measure_Ioi_eq_top_of_measure_Ici_eq_top hbf (hz.1.mp hzne) 0, hz.2.mp hzne⟩

variable [MeasurableVAdd₂ ℝ T]

/-- [kallenberg2021], Theorem 31.4, for probability measures: formulas (i) and (ii) are inverse
bijections between the time-stationary laws with `ξ ≠ 0` almost surely, of mass `1`, and the
cycle-stationary pseudo-laws with `ξ {0} = 1` almost everywhere and `E t_1(ξ) = 1`. The pseudo-laws
can have infinite mass. -/
theorem bijOn_timeToCycle_and_invOn_cycleToTime :
    let A : Set (Measure (Measure ℝ × T)) := {Q | IsProbabilityMeasure Q ∧ IsTimeStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 ≠ 0}
    let B : Set (Measure (Measure ℝ × T)) :=
      {Q | IsCycleStationaryLaw Q ∧ (∀ᵐ z ∂Q, z.1 {0} = 1) ∧ ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂Q = 1}
    Set.BijOn timeToCycle A B ∧ Set.InvOn cycleToTime timeToCycle A B := by
  intro A B
  let A' : Set (Measure (Measure ℝ × T)) :=
    {Q | SigmaFinite Q ∧ IsTimeStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞}
  let B' : Set (Measure (Measure ℝ × T)) :=
    {Q | SigmaFinite Q ∧ IsCycleStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 {0} = 1}
  have hdual : Set.BijOn timeToCycle A' B' ∧ Set.InvOn cycleToTime timeToCycle A' B' ∧
      ∀ Q ∈ B', cycleToTime Q Set.univ = ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂Q := by
    exact bijOn_timeToCycle_and_invOn_cycleToTime_sigmaFinite
  have hAA' : A ⊆ A' := by
    rintro Q ⟨hp, hQ, hne⟩
    let _ : IsProbabilityMeasure Q := hp
    exact ⟨inferInstance, hQ, ae_eq_top_of_isTimeStationaryLaw hQ hne⟩
  have hBB' : B ⊆ B' := by
    rintro Q ⟨hQ, h0, h1⟩
    exact ⟨sigmaFinite_of_lintegral_orderedPoint_ne_top hQ (by rw [h1]; exact ENNReal.one_ne_top), hQ, h0⟩
  have hAB : Set.MapsTo timeToCycle A B := by
    intro Q hQ
    have hQ' : Q ∈ A' := hAA' hQ
    have htQ : timeToCycle Q ∈ B' := hdual.1.mapsTo hQ'
    let _ : IsProbabilityMeasure Q := hQ.1
    refine ⟨htQ.2.1, htQ.2.2, ?_⟩
    rw [← hdual.2.2 (timeToCycle Q) htQ, hdual.2.1.1 hQ']
    exact measure_univ
  have hBA : Set.MapsTo cycleToTime B A := by
    intro Q hQ
    have hQ' : Q ∈ B' := hBB' hQ
    let _ : SigmaFinite Q := hQ'.1
    have hcQ : cycleToTime Q ∈ A' :=
      ⟨sigmaFinite_cycleToTime hQ.1 hQ.2.1, isTimeStationaryLaw_cycleToTime hQ.1 hQ.2.1,
        ae_eq_top_cycleToTime hQ.1⟩
    refine ⟨isProbabilityMeasure_iff.mpr ?_, hcQ.2.1, ?_⟩
    · rw [hdual.2.2 Q hQ']
      exact hQ.2.2
    · filter_upwards [hcQ.2.2] with z hz
      intro hzero
      rw [hzero] at hz
      simp at hz
  have hinv : Set.InvOn cycleToTime timeToCycle A B := hdual.2.1.mono hAA' hBB'
  exact ⟨hinv.bijOn hAB hBA, hinv⟩

end Kallenberg.Internal.PalmMeasures
