/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Kallenberg.Internal.Martingale.OptionalTimes

/-! # Auxiliary results: Finite times and first hits

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

/-- The map from extended nonnegative times to `[0, ∞]` is the identity on `⊤`. -/
private lemma timeToENNReal_eq_top : timeToENNReal ⊤ = ∞ := rfl

/-- The map from extended nonnegative times to `[0, ∞]` is the identity on a finite time. -/
private lemma timeToENNReal_eq_coe (t : ℝ≥0) :
    timeToENNReal (t : WithTop ℝ≥0) = (t : ℝ≥0∞) := rfl

/-- Check of `firstHitTime`: for a continuous path, the time is `t` iff the path is at `y` at the
time `t` and not before. -/
theorem firstHitTime_eq_coe_iff {S : Type*} [TopologicalSpace S] [T1Space S] {x : ℝ≥0 → S} (hx : Continuous x) (y : S) (t : ℝ≥0) :
    firstHitTime y x = t ↔ x t = y ∧ ∀ s < t, x s ≠ y := by
  classical
  let P : Set ℝ≥0 := {s | x s = y}
  have hPclosed : IsClosed P := isClosed_singleton.preimage hx
  have hcoe (hPne : P.Nonempty) :
      firstHitTime y x = ((sInf P : ℝ≥0) : WithTop ℝ≥0) := by
    unfold firstHitTime
    change sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' P) = _
    rw [sInf_image, ← WithTop.coe_sInf hPne (OrderBot.bddBelow P)]
  constructor
  · intro hhit
    have hPne : P.Nonempty := by
      by_contra hne
      have hPempty : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have : firstHitTime y x = ⊤ := by
        unfold firstHitTime
        change sInf ((fun s : ℝ≥0 => (s : WithTop ℝ≥0)) '' P) = _
        rw [hPempty, Set.image_empty, sInf_empty]
      rw [hhit] at this
      exact WithTop.coe_ne_top this
    have hrP : sInf P ∈ P := hPclosed.csInf_mem hPne (OrderBot.bddBelow P)
    have hst : sInf P = t := by
      have := hhit.symm.trans (hcoe hPne)
      exact WithTop.coe_inj.1 this.symm
    constructor
    · rw [← hst]
      exact hrP
    · intro s hs
      have hsP : s ∉ P := by
        intro hsP
        have hle : sInf P ≤ s := csInf_le (OrderBot.bddBelow P) hsP
        rw [hst] at hle
        exact (not_lt_of_ge hle) hs
      simpa [P, hsP]
  · rintro ⟨ht, hbefore⟩
    have hPne : P.Nonempty := ⟨t, ht⟩
    rw [hcoe hPne]
    have hinf : sInf P = t := by
      apply le_antisymm
      · exact csInf_le (OrderBot.bddBelow P) (show t ∈ P from ht)
      · apply le_csInf hPne
        intro s hs
        by_contra hlt
        have hlt' : s < t := lt_of_not_ge hlt
        exact hbefore s hlt' hs
    rw [hinf]

namespace TimeValues

/-- The map from extended nonnegative times to `[0, ∞]` is an order isomorphism. -/
theorem time_iso : ∃ e : WithTop ℝ≥0 ≃o ℝ≥0∞, ∀ t, e t = timeToENNReal t := by
  refine ⟨OrderIso.refl ℝ≥0∞, ?_⟩
  intro t
  induction t using WithTop.recTopCoe with
  | top => rfl
  | coe s => rfl

/-- The map to `[0, ∞]` turns addition of extended nonnegative times into addition. -/
theorem add (r s : WithTop ℝ≥0) :
    timeToENNReal (r + s) = timeToENNReal r + timeToENNReal s := by
  induction r using WithTop.recTopCoe with
  | top =>
    rw [WithTop.top_add, timeToENNReal_eq_top]
    simp
  | coe r =>
    induction s using WithTop.recTopCoe with
    | top =>
      rw [WithTop.add_top, timeToENNReal_eq_top, timeToENNReal_eq_coe]
      simp
    | coe s =>
      rw [timeToENNReal_eq_coe r, timeToENNReal_eq_coe s, ← WithTop.coe_add r s,
        timeToENNReal_eq_coe (r + s)]
      exact WithTop.coe_add r s

/-- For an extended time, the defaulted finite part is the real part of its image in `[0, ∞]`. -/
theorem untop (t : WithTop ℝ≥0) :
    ((t.untopD 0 : ℝ≥0) : ℝ) = (timeToENNReal t).toReal := by
  induction t using WithTop.recTopCoe with
  | top =>
    rw [WithTop.untopD_top, timeToENNReal_eq_top]
    simp
  | coe s =>
    rw [WithTop.untopD_coe, timeToENNReal_eq_coe, ENNReal.coe_toReal]

/-- A continuous path in the extended line that avoids `⊥` and `⊤` has a continuous real part, which
recovers the path after coercion. -/
theorem finite (w : ℝ≥0 → EReal) (hw : Continuous w) (hf : ∀ t, w t ≠ ⊥ ∧ w t ≠ ⊤) :
    Continuous (fun t ↦ (w t).toReal) ∧ ∀ t, ((w t).toReal : EReal) = w t := by
  constructor
  · have hc : ContinuousOn (fun t ↦ (w t).toReal) Set.univ := by
      refine EReal.continuousOn_toReal.comp hw.continuousOn ?_
      intro t _
      rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact hf t
    simpa using hc
  · intro t
    exact EReal.coe_toReal (hf t).2 (hf t).1

/-- The coordinates are measurable on the space of continuous paths in the extended line. -/
private lemma measurable_continuousPath_eval_EReal (t : ℝ≥0) :
    Measurable fun ω : ContinuousPath EReal => ω.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

/-- The coordinate process of a continuous path in the extended line is adapted to the
right-continuous filtration. -/
private lemma adapted_pathRightCont_EReal :
    Adapted (Filtration.pathRightCont (S := EReal) Continuous) fun t ω => ω.1 t := by
  intro t
  refine Measurable.mono ?_ (Filtration.le_rightCont (𝓕 := Filtration.induced
    (fun (t : ℝ≥0) (ω : ContinuousPath EReal) => ω.1 t) measurable_continuousPath_eval_EReal) t) le_rfl
  exact measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)

/-- Evaluation of a continuous path in the extended line is jointly measurable in the time and the
path. -/
theorem joint :
    Measurable (fun z : ℝ≥0 × ContinuousPath EReal => z.2.1 z.1) := by
  have hcont : ∀ ω : ContinuousPath EReal, Continuous fun t : ℝ≥0 => ω.1 t := fun ω => ω.2
  have hmeas : ∀ t : ℝ≥0, Measurable fun ω : ContinuousPath EReal => ω.1 t :=
    measurable_continuousPath_eval_EReal
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ≥0) (ω : ContinuousPath EReal) => ω.1 t) hcont hmeas
  exact h

/-- Shifting a continuous path in the extended line by a measurable random time is jointly
measurable. -/
theorem shift :
    Measurable (fun z : ℝ≥0 × ContinuousPath EReal => z.2.shift z.1) := by
  have hcoord : ∀ t : ℝ≥0, Measurable fun z : ℝ≥0 × ContinuousPath EReal =>
      (z.2.shift z.1).1 t := by
    intro t
    have htime : Measurable fun z : ℝ≥0 × ContinuousPath EReal => t + z.1 :=
      measurable_const.add measurable_fst
    have h := joint.comp (htime.prodMk measurable_snd)
    simpa only [ContinuousPath.shift, shiftPath, Function.comp_def] using h
  have hf : Measurable fun z : ℝ≥0 × ContinuousPath EReal => (z.2.shift z.1).1 :=
    measurable_pi_iff.2 hcoord
  exact Measurable.subtype_mk hf

/-- Mapping a measure on continuous paths in the extended line to all paths is injective. -/
theorem inj :
    Function.Injective (fun μ : Measure (ContinuousPath EReal) => μ.map Subtype.val) := by
  intro μ ν h
  refine Measure.ext fun A hA => ?_
  obtain ⟨B, hB, rfl⟩ := hA
  have h' := congrArg (fun η : Measure (ℝ≥0 → EReal) => η B) h
  simpa only [Measure.map_apply measurable_subtype_coe hB] using h'

/-- The value of a continuous path in the extended line at an optional time, with value at zero on
`⊤`, is measurable for the ambient σ-field. -/
theorem past {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    Measurable[ht.ambientSpace] (fun w ↦ w.1 ((τ w).untopD 0)) := by
  have hT : MeasurableSet[ht.ambientSpace] {w | τ w = ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace ht (measurableSet_singleton ⊤)
  have h0 : StronglyAdapted (Filtration.pathRightCont (S := EReal) Continuous)
      fun t (w : ContinuousPath EReal) => w.1 t :=
    fun t => (adapted_pathRightCont_EReal t).stronglyMeasurable
  have h1 : Measurable[ht.ambientSpace]
      (stoppedValue (fun t (w : ContinuousPath EReal) => w.1 t) τ) :=
    (measurable_stoppedValue
      (h0.isStronglyProgressive_of_continuous fun w => w.2) ht).mono
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace ht) le_rfl
  have h2 : Measurable[ht.ambientSpace] fun w : ContinuousPath EReal => w.1 0 := by
    refine fun B hB => ⟨measurable_continuousPath_eval_EReal 0 hB, fun t => ?_⟩
    exact ((Filtration.pathRightCont (S := EReal) Continuous).mono zero_le _
      (adapted_pathRightCont_EReal 0 hB)).inter (ht t)
  classical
  have h3 : (fun w : ContinuousPath EReal => w.1 ((τ w).untopD 0)) =
      {w | τ w = ⊤}.piecewise (fun w => w.1 0)
        (stoppedValue (fun t (w : ContinuousPath EReal) => w.1 t) τ) := by
    funext w
    by_cases h : τ w = ⊤
    · rw [Set.piecewise_eq_of_mem {w | τ w = ⊤} _ _ h, h, WithTop.untopD_top]
    · rw [Set.piecewise_eq_of_notMem {w | τ w = ⊤} _ _ h, stoppedValue]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
      rw [← hr]
      rfl
  rw [h3]
  exact Measurable.piecewise hT h2 h1

end TimeValues
end Internal.OneDimensionalDiffusions
end Kallenberg
