/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
public import Kallenberg.Internal.OneDimensionalDiffusions.FiniteGreen
import Kallenberg.Internal.OneDimensionalDiffusions.BrownianGreen
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
-- `import all` for the private `isOccupationDensityField_occDensity`
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity

/-! # Auxiliary results: Crossing probabilities under a clock law

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ} {x : ℝ}

/-- Coercing a real path to the extended line does not change the first hitting time of a pair of
real states. -/
private lemma firstHitTimePair_coe_ereal (a b : ℝ) (u : ℝ≥0 → ℝ) :
    firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (u t : EReal)) = firstHitTimePair a b u := by
  simp only [firstHitTimePair, BrownianGreen.firstHitTime_coe]

/-- The open segment between two points of an interval is contained in the interior of the interval.
-/
private lemma Ioo_subset_interior {I : Set ℝ} (hI : I.OrdConnected) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    Set.Ioo a b ⊆ interior I :=
  isOpen_Ioo.subset_interior_iff.2 (Set.Ioo_subset_Icc_self.trans (hI.out ha hb))

/-- For a continuous path in a T1 space, reaching `b` before `a` is the same as exiting `(a, b)` at
the finite time of the exit and being at `b`. -/
private lemma firstHitTime_lt_iff_pair {S : Type*} [TopologicalSpace S] [T1Space S] {u : ℝ≥0 → S} (hu : Continuous u)
    {a b : S} (hab : a ≠ b) :
    firstHitTime b u < firstHitTime a u ↔
      firstHitTimePair a b u < ⊤ ∧ u ((firstHitTimePair a b u).untopD 0) = b := by
  constructor
  · intro hlt
    have hbfin : firstHitTime b u < ⊤ := lt_of_lt_of_le hlt le_top
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hbfin.ne
    have hbr : u r = b := ((firstHitTime_eq_coe_iff hu b r).1 hr.symm).1
    have hba : (r : WithTop ℝ≥0) ≤ firstHitTime a u := hr.le.trans hlt.le
    have hpair : firstHitTimePair a b u = (r : WithTop ℝ≥0) := by
      rw [firstHitTimePair, ← hr, min_eq_right hba]
    refine ⟨?_, ?_⟩
    · rw [hpair]
      exact WithTop.coe_lt_top r
    · rw [hpair, WithTop.untopD_coe]
      exact hbr
  · rintro ⟨hfin, hb⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
    have hpair : firstHitTimePair a b u = (r : WithTop ℝ≥0) := hr.symm
    have hbr : u r = b := by
      rw [hpair, WithTop.untopD_coe] at hb
      exact hb
    have hbeq : firstHitTime b u = firstHitTimePair a b u := by
      apply le_antisymm
      · exact sInf_le ⟨r, hbr, hpair.symm⟩
      · exact min_le_right _ _
    have hle_a : firstHitTimePair a b u ≤ firstHitTime a u := min_le_left _ _
    have hne_a : firstHitTimePair a b u ≠ firstHitTime a u := by
      intro heq
      have har : u r = a := ((firstHitTime_eq_coe_iff hu a r).1 (heq.symm.trans hpair)).1
      exact hab (har.symm.trans hbr)
    have hlt_a : firstHitTimePair a b u < firstHitTime a u := lt_of_le_of_ne hle_a hne_a
    rwa [hbeq]

/-- The law of the time-changed Brownian motion started at a finite point of the closure of `I`. -/
theorem NaturalClock.law (hp : IsTimeChangeMeasure I P ν) (h : SpeedSupport.Base I ν)
    (hw : IsRealBrownianFamily W) (hx : x ∈ closure I) :
    P (x : EReal) = (W x).map (TraceContinuity.changed ν) := by
  apply TimeValues.inj
  change (P (x : EReal)).map Subtype.val = ((W x).map (TraceContinuity.changed ν)).map Subtype.val
  rw [Measure.map_map measurable_subtype_coe (TraceContinuity.meas ν)]
  rw [hp.map_eq W occDensity hw (isOccupationDensityField_occDensity hw) x hx]
  refine Measure.map_congr ?_
  filter_upwards [TraceContinuity.paths h hw hx] with w hw'
  funext t
  exact (hw'.2.1 t).symm

/-- Check of `IsTimeChangeMeasure`: a regular diffusion which is a time-changed Brownian motion is
on a natural scale. So the statements below that assume `IsTimeChangeMeasure I P ν` do not assume
`IsOnNaturalScale I P`. -/
theorem isOnNaturalScale_of_isTimeChangeMeasure (hP : IsRegularDiffusion I P) {ν : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) : IsOnNaturalScale I P := by
  rw [IsOnNaturalScale, isScaleFunction_iff_forall_measure_firstHitTime_lt hP (p := id) monotoneOn_id]
  intro a ha b hb hab x hx
  simp only [id]
  have hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hxI : x ∈ I := hP.ordConnected.out ha hb hx
  have hxcl : x ∈ closure I := subset_closure hxI
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hlaw := NaturalClock.law hν hbase hw hxcl
  have hPfin : ∀ᵐ ω ∂P (x : EReal), firstHitTimePair (a : EReal) (b : EReal) ω.1 < ⊤ :=
    (exists_meanExitTime_le hP ha hb).2 x hx
  have hTfin : ∀ᵐ w ∂W x, firstHitTimePair (a : EReal) (b : EReal) (TraceContinuity.changed ν w).1 < ⊤ := by
    have h : ∀ᵐ ω ∂(W x).map (TraceContinuity.changed ν), firstHitTimePair (a : EReal) (b : EReal) ω.1 < ⊤ := by
      rw [← hlaw]
      exact hPfin
    exact ae_of_ae_map (TraceContinuity.meas ν).aemeasurable h
  have hHfin : ∀ᵐ w ∂W x, firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (w.1 t : EReal)) < ⊤ := by
    filter_upwards [BrownianLevels.start hw x] with w hw'
    obtain ⟨t, ht⟩ := hw'.2.2 a
    rw [firstHitTimePair_coe_ereal]
    have hle : firstHitTime a w.1 ≤ (t : WithTop ℝ≥0) := by
      unfold firstHitTime
      exact sInf_le ⟨t, ht, rfl⟩
    rw [firstHitTimePair]
    exact (min_le_left _ _).trans_lt (hle.trans_lt (WithTop.coe_lt_top t))
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (a : EReal) (b : EReal) := by
    intro y hy hmem
    have hyab : a < y ∧ y < b := ⟨EReal.coe_lt_coe_iff.1 hmem.1, EReal.coe_lt_coe_iff.1 hmem.2⟩
    have hyint : y ∈ interior I := Ioo_subset_interior hP.ordConnected ha hb ⟨hyab.1, hyab.2⟩
    exact Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1 hyint hy
  have hd : ∀ y : ℝ, (y : EReal) = (a : EReal) ∨ (y : EReal) = (b : EReal) → y ∈ closure I := by
    intro y hy
    rcases hy with h | h
    · have hya : y = a := EReal.coe_injective h
      exact hya ▸ subset_closure ha
    · have hyb : y = b := EReal.coe_injective h
      exact hyb ▸ subset_closure hb
  have hexit := TraceExit.exit hbase hw (EReal.coe_le_coe_iff.2 hx.1) (EReal.coe_le_coe_iff.2 hx.2) hc hd
  have hevent : (TraceContinuity.changed ν ⁻¹'
        {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}) =ᵐ[W x]
      {w : ContinuousPath ℝ | firstHitTime b w.1 < firstHitTime a w.1} := by
    filter_upwards [hexit, hTfin, hHfin] with w hex hT hH
    dsimp only at hex
    have hH' : firstHitTimePair a b w.1 < ⊤ := by
      rwa [firstHitTimePair_coe_ereal] at hH
    have hHeq : (firstHitTimePair (a : EReal) (b : EReal) (fun t ↦ (w.1 t : EReal))).untopD 0 =
        (firstHitTimePair a b w.1).untopD 0 := by
      rw [firstHitTimePair_coe_ereal]
    have hTeq : (TraceContinuity.changed ν w).1
        ((firstHitTimePair (a : EReal) (b : EReal) (TraceContinuity.changed ν w).1).untopD 0) =
        (w.1 ((firstHitTimePair a b w.1).untopD 0) : EReal) := by
      have h := hex.2.2 hT.ne
      rwa [hHeq] at h
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · change firstHitTime (b : EReal) (TraceContinuity.changed ν w).1 <
        firstHitTime (a : EReal) (TraceContinuity.changed ν w).1 at h
      rw [firstHitTime_lt_iff_pair (a := (a : EReal)) (b := (b : EReal))
        (TraceContinuity.changed ν w).2 (EReal.coe_injective.ne hab.ne)] at h
      rw [firstHitTime_lt_iff_pair (a := a) (b := b) w.2 hab.ne]
      exact ⟨hH', EReal.coe_eq_coe_iff.1 (hTeq.symm.trans h.2)⟩
    · change firstHitTime (b : EReal) (TraceContinuity.changed ν w).1 <
        firstHitTime (a : EReal) (TraceContinuity.changed ν w).1
      rw [firstHitTime_lt_iff_pair (a := a) (b := b) w.2 hab.ne] at h
      rw [firstHitTime_lt_iff_pair (a := (a : EReal)) (b := (b : EReal))
        (TraceContinuity.changed ν w).2 (EReal.coe_injective.ne hab.ne)]
      refine ⟨hT, ?_⟩
      rw [hTeq]
      have hbE : (w.1 ((firstHitTimePair a b w.1).untopD 0) : EReal) = (b : EReal) := by
        rw [h.2]
      exact hbE
  have hmeasE : MeasurableSet {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1} :=
    CrossingLaw.measurableSet_firstHitTime_lt (a : EReal) (b : EReal)
  have hmeasure : (P (x : EReal)) {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1} =
      (W x) {w : ContinuousPath ℝ | firstHitTime b w.1 < firstHitTime a w.1} := by
    calc
      (P (x : EReal)) {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}
          = ((W x).map (TraceContinuity.changed ν))
              {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1} := by
            rw [hlaw]
      _ = (W x) ((TraceContinuity.changed ν) ⁻¹'
              {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}) :=
            Measure.map_apply (TraceContinuity.meas ν) hmeasE
      _ = (W x) {w : ContinuousPath ℝ | firstHitTime b w.1 < firstHitTime a w.1} := measure_congr hevent
  calc
    (P (x : EReal)).real {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}
        = ((P (x : EReal)) {ω : ContinuousPath EReal | firstHitTime (b : EReal) ω.1 < firstHitTime (a : EReal) ω.1}).toReal := rfl
    _ = ((W x) {w : ContinuousPath ℝ | firstHitTime b w.1 < firstHitTime a w.1}).toReal := by rw [hmeasure]
    _ = (W x).real {w : ContinuousPath ℝ | firstHitTime b w.1 < firstHitTime a w.1} := rfl
    _ = (x - a) / (b - a) := FiniteGreen.upper hw hab hx.1 hx.2

end Internal.OneDimensionalDiffusions
end Kallenberg
