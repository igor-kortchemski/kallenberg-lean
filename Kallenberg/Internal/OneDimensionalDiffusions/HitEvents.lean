/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Martingale.OptionalTimes
import Kallenberg.Martingale.HittingTimes
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Stopping times and ordered crossing

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`: the first
entry times of closed sets by continuous paths are optional, the levels are crossed in order, and
the hitting times are additive under the shift. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions
namespace HitEvents

/-- The hitting time of a state is at most every time at which the path is there. -/
private lemma firstHitTime_le {S : Type*} {y : S} {x : ℝ≥0 → S} {t : ℝ≥0} (h : x t = y) : firstHitTime y x ≤ t :=
  sInf_le ⟨t, h, rfl⟩

/-- A finite hitting time of a continuous path is attained. -/
private lemma eval_of_firstHitTime_eq {S : Type*} [TopologicalSpace S] [T1Space S] {y : S} {x : ℝ≥0 → S} (hx : Continuous x) {t : ℝ≥0}
    (h : firstHitTime y x = t) : x t = y :=
  ((firstHitTime_eq_coe_iff hx y t).1 h).1

/-- A continuous path in the extended line hits, before the time `t`, every level between its values
at the times `0` and `t`. -/
private lemma firstHitTime_le_of_mem_uIcc (w : ContinuousPath EReal) {y : EReal} {t : ℝ≥0} (hy : y ∈ Set.uIcc (w.1 0) (w.1 t)) :
    firstHitTime y w.1 ≤ t := by
  obtain ⟨r, hr, hry⟩ := intermediate_value_uIcc (w.2.continuousOn (s := Set.uIcc 0 t)) hy
  rw [Set.uIcc_of_le (zero_le : (0 : ℝ≥0) ≤ t)] at hr
  exact (firstHitTime_le hry).trans (WithTop.coe_le_coe.2 hr.2)

/-- The first entry time of a closed set by a continuous path is optional for the right-continuous
filtration of the paths. -/
theorem stop {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {D : Set S} (hd : IsClosed D) :
    IsStoppingTime (Filtration.pathRightCont Continuous) (debut {p : ℝ≥0 × ContinuousPath S | p.2.1 p.1 ∈ D}) := by
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  let X : ℝ≥0 → ContinuousPath S → S := fun t w ↦ w.1 t
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply t).comp measurable_subtype_coe
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath S)) := Filtration.induced X hm
  have hX : Adapted 𝓕 X := fun t ↦ measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)
  have hpos : IsStoppingTime 𝓕.rightCont (hittingPos X D) :=
    isWeaklyOptional_iff.1 (isWeaklyOptional_hittingPos_of_isClosed hX (fun w ↦ w.2) hd)
  intro t
  have h0 : MeasurableSet[𝓕.rightCont t] {w | X 0 w ∈ D} :=
    𝓕.rightCont.mono (zero_le : (0 : ℝ≥0) ≤ t) _ (Filtration.le_rightCont (𝓕 := 𝓕) 0 _ (hX 0 hd.measurableSet))
  have heq : {w | debut {p : ℝ≥0 × ContinuousPath S | p.2.1 p.1 ∈ D} w ≤ t} = {w | X 0 w ∈ D} ∪ {w | hittingPos X D w ≤ t} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases hw : X 0 w ∈ D
    · have h : debut {p : ℝ≥0 × ContinuousPath S | p.2.1 p.1 ∈ D} w ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := sInf_le ⟨0, hw, rfl⟩
      exact ⟨fun _ ↦ Or.inl hw, fun _ ↦ h.trans (WithTop.coe_le_coe.2 zero_le)⟩
    · have h : debut {p : ℝ≥0 × ContinuousPath S | p.2.1 p.1 ∈ D} w = hittingPos X D w := by
        have hs : {s : ℝ≥0 | (s, w) ∈ {p : ℝ≥0 × ContinuousPath S | p.2.1 p.1 ∈ D}} = {s : ℝ≥0 | 0 < s ∧ X s w ∈ D} := by
          ext s
          refine ⟨fun hs ↦ ⟨pos_iff_ne_zero.2 ?_, hs⟩, fun hs ↦ hs.2⟩
          rintro rfl
          exact hw hs
        unfold debut hittingPos
        rw [hs]
      rw [h]
      exact ⟨Or.inr, fun h' ↦ h'.resolve_left hw⟩
  change MeasurableSet[𝓕.rightCont t] _
  rw [heq]
  exact h0.union (hpos t)

/-- The hitting time of a state of the extended line by a continuous path is optional for the
right-continuous filtration of the paths. -/
theorem hit (a : EReal) : IsStoppingTime (Filtration.pathRightCont Continuous) (fun w : ContinuousPath EReal ↦ firstHitTime a w.1) :=
  stop (isClosed_singleton (x := a))

/-- A continuous path in the extended line, started in `[a, b]`, stays in the open interval before
it hits `a` or `b`. -/
theorem inside (w : ContinuousPath EReal) {a b : EReal} (hx : w.1 0 ∈ Set.Icc a b) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) < firstHitTimePair a b w.1) : w.1 s ∈ Set.Ioo a b := by
  obtain ⟨ha, hb⟩ := lt_min_iff.1 hs
  constructor
  · by_contra! h
    exact ha.not_ge (firstHitTime_le_of_mem_uIcc w (Set.mem_uIcc.2 (Or.inr ⟨h, hx.1⟩)))
  · by_contra! h
    exact hb.not_ge (firstHitTime_le_of_mem_uIcc w (Set.mem_uIcc.2 (Or.inl ⟨hx.2, h⟩)))

/-- A continuous path in the extended line hits a level between its starting point and `z` no later
than `z`. -/
theorem cross (w : ContinuousPath EReal) {y z : EReal} (hy : y ∈ Set.uIcc (w.1 0) z) : firstHitTime y w.1 ≤ firstHitTime z w.1 := by
  cases h : firstHitTime z w.1 with
  | top => exact le_top
  | coe t =>
    rw [← eval_of_firstHitTime_eq w.2 h] at hy
    exact firstHitTime_le_of_mem_uIcc w hy

/-- Before the hitting time of a state by a continuous path, this time is the elapsed time plus the
hitting time of the shifted path. -/
theorem residual {S : Type*} [TopologicalSpace S] [T1Space S] (w : ContinuousPath S) (y : S) (s : ℝ≥0)
    (hs : (s : WithTop ℝ≥0) ≤ firstHitTime y w.1) : firstHitTime y w.1 = s + firstHitTime y (w.shift s).1 := by
  apply le_antisymm
  · cases h : firstHitTime y (w.shift s).1 with
    | top => exact le_top.trans_eq (WithTop.add_top _).symm
    | coe t =>
      have ht : w.1 (t + s) = y := eval_of_firstHitTime_eq (w.shift s).2 h
      rw [← WithTop.coe_add, add_comm s t]
      exact firstHitTime_le ht
  · cases h : firstHitTime y w.1 with
    | top => exact le_top
    | coe t =>
      rw [h] at hs
      have hst : s ≤ t := WithTop.coe_le_coe.1 hs
      have ht : (w.shift s).1 (t - s) = y := by
        change w.1 (t - s + s) = y
        rw [tsub_add_cancel_of_le hst]
        exact eval_of_firstHitTime_eq w.2 h
      calc (s : WithTop ℝ≥0) + firstHitTime y (w.shift s).1 ≤ s + ((t - s : ℝ≥0) : WithTop ℝ≥0) := by
            gcongr
            exact firstHitTime_le ht
        _ = t := by rw [← WithTop.coe_add, add_tsub_cancel_of_le hst]

/-- Before the first hitting time of two states by a continuous path, this time is the elapsed time
plus that of the shifted path. -/
theorem residual_pair {S : Type*} [TopologicalSpace S] [T1Space S] (w : ContinuousPath S) (a b : S) (s : ℝ≥0)
    (hs : (s : WithTop ℝ≥0) ≤ firstHitTimePair a b w.1) : firstHitTimePair a b w.1 = s + firstHitTimePair a b (w.shift s).1 := by
  obtain ⟨ha, hb⟩ := le_min_iff.1 hs
  unfold firstHitTimePair
  rw [residual w a s ha, residual w b s hb, min_add_add_left]

/-- The first hitting time of two states of the extended line by a continuous path is optional for
the right-continuous filtration of the paths. -/
theorem hit_pair (a b : EReal) :
    IsStoppingTime (Filtration.pathRightCont Continuous) (fun w : ContinuousPath EReal ↦ firstHitTimePair a b w.1) :=
  (isStoppingTime_max_and_min (hit a) (hit b)).2

end HitEvents
end Internal.OneDimensionalDiffusions
end Kallenberg
