/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.GapRanks
public import Kallenberg.Internal.LocalTime.MarkMeasure
public import Kallenberg.Internal.LocalTime.RegenerativeVisitSets
public import Kallenberg.Internal.Martingale.Debut
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Kallenberg.Internal.Feller.GoodPath
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
import all Kallenberg.Internal.LocalTime.GapPaths
import all Kallenberg.Internal.Martingale.Debut

/-! # Auxiliary results: Measurable completed and full gap lists

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionGeometry`.

The method: if a random path `x` and its entry process `entryTime (x.timesAt a)` are both measurable
for a σ-field, then so are all the countable observations of its gaps, since the gaps are indexed by
the valid entry codes. This is applied to the completion of the σ-field of the probability space,
and, for the path stopped at `t`, to the σ-field at the time `t` of a complete filtration. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Countable observations of the gaps of a right-closed set -/

/-- The right end of a gap as a countable infimum of entry times at the positive queries. -/
private lemma gapEnd_eq_iInf_finish (C : Set ℝ≥0) (s : ℝ≥0) :
    gapEnd C s = ⨅ n : ℕ, if s < MarkMeasure.query n then MarkMeasure.finish (entryTime C) n else ⊤ := by
  apply le_antisymm
  · refine le_iInf fun n ↦ ?_
    split_ifs with hn
    · refine le_sInf ?_
      rintro _ ⟨t, ⟨hqt, htC⟩, rfl⟩
      exact sInf_le ⟨t, ⟨hn.trans_le hqt, htC⟩, rfl⟩
    · exact le_top
  · refine le_sInf ?_
    rintro _ ⟨c, ⟨hsc, hcC⟩, rfl⟩
    obtain ⟨n, hn⟩ := MarkMeasure.denseRange_query.exists_mem_open (s := Set.Ioo s c) isOpen_Ioo
      (Set.nonempty_Ioo.mpr hsc)
    refine iInf_le_of_le n ?_
    rw [ite_eq_left hn.1]
    exact sInf_le ⟨c, ⟨hn.2.le, hcC⟩, rfl⟩

/-- Every gap start is the reconstructed left end of a valid entry code. -/
private lemma exists_valid_start_eq {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) {s : ℝ≥0}
    (hs : s ∈ gapStarts C) :
    ∃ i, MarkMeasure.valid (entryTime C) i ∧ MarkMeasure.start (entryTime C) i = s := by
  let i := (MarkMeasure.validEquivGapStarts hC).symm ⟨s, hs⟩
  exact ⟨i.1, i.2, congrArg Subtype.val ((MarkMeasure.validEquivGapStarts hC).apply_symm_apply ⟨s, hs⟩)⟩

/-- Distinct valid entry codes have distinct reconstructed left ends. -/
private lemma injOn_start (e : ℝ≥0 → WithTop ℝ≥0) :
    Set.InjOn (MarkMeasure.start e) {i | MarkMeasure.valid e i} := by
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (hj.2 i h hi.1)
  · exact h
  · exact absurd hij.symm (hi.2 j h hj.1)

/-- The number of gaps with a property is the number of valid entry codes with this property. -/
private lemma encard_gapStarts_eq {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (Q : ℝ≥0 → Prop) :
    {s ∈ gapStarts C | Q s}.encard =
      {i | MarkMeasure.valid (entryTime C) i ∧ Q (MarkMeasure.start (entryTime C) i)}.encard := by
  have himg : {s ∈ gapStarts C | Q s} = MarkMeasure.start (entryTime C) ''
      {i | MarkMeasure.valid (entryTime C) i ∧ Q (MarkMeasure.start (entryTime C) i)} := by
    ext s
    constructor
    · rintro ⟨hs, hQ⟩
      obtain ⟨i, hi, rfl⟩ := exists_valid_start_eq hC hs
      exact ⟨i, ⟨hi, hQ⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hQ⟩, rfl⟩
      exact ⟨MarkMeasure.valid_entryTime_start_mem_gapStarts hC hi, hQ⟩
  rw [himg]
  exact ((injOn_start (entryTime C)).mono fun _ hi ↦ hi.1).encard_image

section Core

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {C : Ω → Set ℝ≥0}

/-- The right end after a measurable random time is measurable with the entry process. -/
private lemma measurable_gapEnd_of_entry (he : Measurable fun ω ↦ entryTime (C ω)) {s : Ω → ℝ≥0} (hs : Measurable s) :
    Measurable fun ω ↦ gapEnd (C ω) (s ω) := by
  simp_rw [gapEnd_eq_iInf_finish]
  exact Measurable.iInf fun n ↦ Measurable.ite (measurableSet_lt hs measurable_const)
    ((MarkMeasure.measurable_finish n).comp he) measurable_const

/-- The event that a code is valid and its left end has a measurable property is measurable. -/
private lemma measurableSet_code (he : Measurable fun ω ↦ entryTime (C ω)) {Q : Ω → ℝ≥0 → Prop}
    (hQ : ∀ s : Ω → ℝ≥0, Measurable s → MeasurableSet {ω | Q ω (s ω)}) (i : ℕ) :
    MeasurableSet {ω | MarkMeasure.valid (entryTime (C ω)) i ∧ Q ω (MarkMeasure.start (entryTime (C ω)) i)} :=
  (he (MarkMeasure.measurableSet_valid i)).inter (hQ _ ((MarkMeasure.measurable_start i).comp he))

/-- The number of gaps with a measurable property is measurable. -/
private lemma measurable_encard_gaps (hC : ∀ ω, ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C ω) → t ∈ C ω)
    (he : Measurable fun ω ↦ entryTime (C ω)) {Q : Ω → ℝ≥0 → Prop}
    (hQ : ∀ s : Ω → ℝ≥0, Measurable s → MeasurableSet {ω | Q ω (s ω)}) :
    Measurable fun ω ↦ {s ∈ gapStarts (C ω) | Q ω s}.encard := by
  simp_rw [fun ω ↦ encard_gapStarts_eq (hC ω) (Q ω)]
  refine measurable_encard.comp (measurable_set_iff.2 fun i ↦ ?_)
  exact measurableSet_setOfPred.1 (measurableSet_code he hQ i)

/-- The existence of a gap with a measurable property is a measurable event. -/
private lemma measurableSet_exists_gap (hC : ∀ ω, ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C ω) → t ∈ C ω)
    (he : Measurable fun ω ↦ entryTime (C ω)) {Q : Ω → ℝ≥0 → Prop}
    (hQ : ∀ s : Ω → ℝ≥0, Measurable s → MeasurableSet {ω | Q ω (s ω)}) :
    MeasurableSet {ω | ∃ s ∈ gapStarts (C ω), Q ω s} := by
  have hset : {ω | ∃ s ∈ gapStarts (C ω), Q ω s} = ⋃ i : ℕ,
      {ω | MarkMeasure.valid (entryTime (C ω)) i ∧ Q ω (MarkMeasure.start (entryTime (C ω)) i)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs, hQs⟩
      obtain ⟨i, hi, rfl⟩ := exists_valid_start_eq (hC ω) hs
      exact ⟨i, hi, hQs⟩
    · rintro ⟨i, hi, hQi⟩
      exact ⟨_, MarkMeasure.valid_entryTime_start_mem_gapStarts (hC ω) hi, hQi⟩
  rw [hset]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_code he hQ i

/-- The infimum of the gap starts with a measurable property is measurable. -/
private lemma measurable_sInf_gaps (hC : ∀ ω, ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C ω) → t ∈ C ω)
    (he : Measurable fun ω ↦ entryTime (C ω)) {Q : Ω → ℝ≥0 → Prop}
    (hQ : ∀ s : Ω → ℝ≥0, Measurable s → MeasurableSet {ω | Q ω (s ω)}) :
    Measurable fun ω ↦ sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {s ∈ gapStarts (C ω) | Q ω s}) := by
  classical
  have hfun : (fun ω ↦ sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {s ∈ gapStarts (C ω) | Q ω s})) = fun ω ↦
      ⨅ i : ℕ, if MarkMeasure.valid (entryTime (C ω)) i ∧ Q ω (MarkMeasure.start (entryTime (C ω)) i) then
        (MarkMeasure.start (entryTime (C ω)) i : ℝ≥0∞) else ⊤ := by
    funext ω
    apply le_antisymm
    · refine le_iInf fun i ↦ ?_
      split_ifs with hi
      · exact sInf_le ⟨_, ⟨MarkMeasure.valid_entryTime_start_mem_gapStarts (hC ω) hi.1, hi.2⟩, rfl⟩
      · exact le_top
    · refine le_sInf ?_
      rintro _ ⟨s, ⟨hs, hQs⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := exists_valid_start_eq (hC ω) hs
      refine iInf_le_of_le i ?_
      rw [ite_eq_left ⟨hi, hQs⟩]
  rw [hfun]
  exact Measurable.iInf fun i ↦ Measurable.ite (measurableSet_code he hQ i)
    (((MarkMeasure.measurable_start i).comp he).coe_nnreal_ennreal) measurable_const

/-- The length test of a gap at a measurable random left end is measurable. -/
private lemma measurableSet_long (he : Measurable fun ω ↦ entryTime (C ω)) (h : ℝ≥0) {s : Ω → ℝ≥0} (hs : Measurable s) :
    MeasurableSet {ω | (s ω + h : ℝ≥0∞) < gapEnd (C ω) (s ω)} :=
  measurableSet_lt (hs.coe_nnreal_ennreal.add_const _) (measurable_gapEnd_of_entry he hs)

/-- The left end of the long gap of a given rank is measurable. -/
private lemma measurable_nth_of_entry (hC : ∀ ω, ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C ω) → t ∈ C ω)
    (he : Measurable fun ω ↦ entryTime (C ω)) (h : ℝ≥0) (n : ℕ) :
    Measurable fun ω ↦ nthLongGapStart (C ω) h n := by
  have hset : ∀ ω, {s ∈ longGapStarts (C ω) h | (longGapStarts (C ω) h ∩ Set.Iio s).encard = n} =
      {s ∈ gapStarts (C ω) | (s + h : ℝ≥0∞) < gapEnd (C ω) s ∧
        {r ∈ gapStarts (C ω) | (r + h : ℝ≥0∞) < gapEnd (C ω) r ∧ r < s}.encard = n} := by
    intro ω
    have hpred : ∀ s, longGapStarts (C ω) h ∩ Set.Iio s =
        {r ∈ gapStarts (C ω) | (r + h : ℝ≥0∞) < gapEnd (C ω) r ∧ r < s} := by
      intro s
      ext r
      exact and_assoc
    ext s
    simp only [Set.mem_ofPred_eq, hpred]
    exact and_assoc
  unfold nthLongGapStart
  simp_rw [hset]
  refine measurable_sInf_gaps hC he fun s hs ↦ (measurableSet_long he h hs).inter ?_
  exact measurable_encard_gaps hC he
    (Q := fun ω r ↦ (r + h : ℝ≥0∞) < gapEnd (C ω) r ∧ r < s ω)
    (fun r hr ↦ by
      have hlt : MeasurableSet {ω | r ω < s ω} := measurableSet_lt hr hs
      exact (measurableSet_long he h hr).inter hlt) (measurableSet_singleton (n : ℕ∞))

end Core

section Paths

variable {S : Type*} [TopologicalSpace S] {a : S}

/-- A random path is measurable if its values at the fixed times are measurable. -/
private lemma measurable_cadlagPath_of_eval [MeasurableSpace S] {Ω : Type*} {mΩ : MeasurableSpace Ω} {y : Ω → CadlagPath S}
    (hy : ∀ u, Measurable fun ω ↦ (y ω).1 u) : Measurable y := by
  have h := Measurable.subtype_mk (p := IsCadlag) (measurable_pi_iff.2 hy) (h := fun ω ↦ (y ω).2)
  exact h

section CoreMarks

variable [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {mΩ : MeasurableSpace Ω} {x : Ω → CadlagPath S}

/-- The excursion from a measurable random time is measurable with the path and its entry process.
No gap needs to start at this time. -/
private lemma measurable_excursionFrom_of_entry (hx : Measurable x) (he : Measurable fun ω ↦ entryTime ((x ω).timesAt a))
    {s : Ω → ℝ≥0} (hs : Measurable s) : Measurable fun ω ↦ (x ω).excursionFrom a (s ω) := by
  classical
  let nodeMetricSpace : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  refine measurable_cadlagPath_of_eval fun r ↦ ?_
  change Measurable fun ω ↦ if (r : ℝ≥0∞) < ((x ω).shift (s ω)).excursionLength a then (x ω).1 (r + s ω) else a
  refine Measurable.ite ?_ (Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous (Y := fun t ω ↦ (x ω).1 t)
    (fun t ↦ (measurable_pi_apply t).comp (measurable_subtype_coe.comp hx)) (fun ω ↦ (x ω).2.isRightContinuous)
    (hs.const_add r)) measurable_const
  have hset : {ω | (r : ℝ≥0∞) < ((x ω).shift (s ω)).excursionLength a} =
      {ω | (s ω : ℝ≥0∞) + r < gapEnd ((x ω).timesAt a) (s ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← excursionLength_shift (x ω) a (s ω), ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
  rw [hset]
  exact measurableSet_long he r hs

/-- The number of excursions in a measurable set completed by a measurable random time is
measurable. -/
private lemma measurable_count_of_entry (hx : Measurable x) (he : Measurable fun ω ↦ entryTime ((x ω).timesAt a))
    {r : Ω → ℝ≥0∞} (hr : Measurable r) {A : Set (CadlagPath S)} (hA : MeasurableSet A) :
    Measurable fun ω ↦ (x ω).excursionCount a (r ω) A :=
  measurable_encard_gaps (fun ω ↦ timesAt_rightClosed (x ω) a) he
    (Q := fun ω s ↦ gapEnd ((x ω).timesAt a) s ≤ r ω ∧ (x ω).excursionFrom a s ∈ A) fun _ hs ↦
      (measurableSet_le (measurable_gapEnd_of_entry he hs) hr).inter (measurable_excursionFrom_of_entry hx he hs hA)

omit [MeasurableSpace S] [BorelSpace S] in
/-- The event that a long gap ends by a measurable random time is measurable. -/
private lemma measurableSet_exists_long_of_entry (he : Measurable fun ω ↦ entryTime ((x ω).timesAt a))
    {r : Ω → ℝ≥0∞} (hr : Measurable r) (h : ℝ≥0) :
    MeasurableSet {ω | ∃ s ∈ longGapStarts ((x ω).timesAt a) h, gapEnd ((x ω).timesAt a) s ≤ r ω} := by
  have hset : {ω | ∃ s ∈ longGapStarts ((x ω).timesAt a) h, gapEnd ((x ω).timesAt a) s ≤ r ω} =
      {ω | ∃ s ∈ gapStarts ((x ω).timesAt a), (s + h : ℝ≥0∞) < gapEnd ((x ω).timesAt a) s ∧
        gapEnd ((x ω).timesAt a) s ≤ r ω} := by
    ext ω
    exact exists_congr fun s ↦ and_assoc
  rw [hset]
  exact measurableSet_exists_gap (fun ω ↦ timesAt_rightClosed (x ω) a) he fun s hs ↦
    (measurableSet_long he h hs).inter (measurableSet_le (measurable_gapEnd_of_entry he hs) hr)

end CoreMarks

/-! ### Paths that agree up to a time -/

/-- The path stopped at the time `t`. -/
private noncomputable def stopAt (t : ℝ≥0) (x : CadlagPath S) : CadlagPath S :=
  ⟨fun u ↦ x.1 (min u t), Kallenberg.Internal.Feller.isCadlag_min_const x.2 t⟩

/-- The stopped path agrees with the path up to the stopping time. -/
private lemma stopAt_apply {t : ℝ≥0} (x : CadlagPath S) : ∀ r ≤ t, x.1 r = (stopAt t x).1 r := by
  intro r hr
  change x.1 r = x.1 (min r t)
  rw [min_eq_left hr]

/-- If two paths agree up to `t`, a gap of the first one that ends by `t` is a gap of the second
one, with the same end and the same excursion. -/
private lemma gap_transfer [T1Space S] {x y : CadlagPath S} {t : ℝ≥0} (hxy : ∀ r ≤ t, x.1 r = y.1 r) {s : ℝ≥0}
    (hs : s ∈ gapStarts (x.timesAt a)) (hle : gapEnd (x.timesAt a) s ≤ t) :
    s ∈ gapStarts (y.timesAt a) ∧ gapEnd (y.timesAt a) s = gapEnd (x.timesAt a) s ∧
      y.excursionFrom a s = x.excursionFrom a s := by
  have hne : gapEnd (x.timesAt a) s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hxb := timesAt_gapEnd_toNNReal hs hne
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, (b : ℝ≥0∞) = gapEnd (x.timesAt a) s := ⟨_, ENNReal.coe_toNNReal hne⟩
  rw [← hb, ENNReal.toNNReal_coe] at hxb
  have hbt : b ≤ t := by rw [← hb] at hle; exact ENNReal.coe_le_coe.1 hle
  have hsb : s < b := by have h2 := hs.2; rw [← hb] at h2; exact ENNReal.coe_lt_coe.1 h2
  have hend : gapEnd (y.timesAt a) s = gapEnd (x.timesAt a) s := by
    apply le_antisymm
    · rw [← hb]
      exact sInf_le ⟨b, ⟨hsb, (hxy b hbt).symm.trans hxb⟩, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨d, ⟨hsd, hd⟩, rfl⟩
      rcases le_total d t with hdt | htd
      · exact sInf_le ⟨d, ⟨hsd, (hxy d hdt).trans hd⟩, rfl⟩
      · exact hle.trans (ENNReal.coe_le_coe.2 htd)
  refine ⟨⟨?_, by rw [hend]; exact hs.2⟩, hend, ?_⟩
  · rw [mem_closure_iff]
    intro o ho hso
    obtain ⟨r, ⟨hro, hrb⟩, hrC⟩ := mem_closure_iff.1 hs.1 (o ∩ Set.Iio b) (ho.inter isOpen_Iio) ⟨hso, hsb⟩
    exact ⟨r, hro, (hxy r (hrb.le.trans hbt)).symm.trans hrC⟩
  · have hLx := excursionLength_shift x a s
    have hLy := excursionLength_shift y a s
    have hL : (y.shift s).excursionLength a = (x.shift s).excursionLength a :=
      (ENNReal.add_right_inj ENNReal.coe_ne_top).1 (hLy.trans (hend.trans hLx.symm))
    apply Subtype.ext
    funext r
    change (if (r : ℝ≥0∞) < (y.shift s).excursionLength a then y.1 (r + s) else a) =
      if (r : ℝ≥0∞) < (x.shift s).excursionLength a then x.1 (r + s) else a
    rw [hL]
    split_ifs with hr
    · have hrb : (s : ℝ≥0∞) + r < b := by
        rw [hb, ← hLx]
        exact ENNReal.add_lt_add_left ENNReal.coe_ne_top hr
      rw [← ENNReal.coe_add, ENNReal.coe_lt_coe] at hrb
      rw [add_comm r s]
      exact (hxy _ (hrb.le.trans hbt)).symm
    · rfl

/-- If two paths agree up to `t`, the long gaps of the first one that start before a gap start
`s ≤ t` are long gaps of the second one. -/
private lemma long_transfer [T1Space S] {x y : CadlagPath S} {t : ℝ≥0} (hxy : ∀ r ≤ t, x.1 r = y.1 r) {s : ℝ≥0} (hst : s ≤ t)
    (hs : s ∈ closure (x.timesAt a)) (h : ℝ≥0) :
    longGapStarts (x.timesAt a) h ∩ Set.Iio s ⊆ longGapStarts (y.timesAt a) h ∩ Set.Iio s := by
  rintro r ⟨hr, hrs⟩
  have hend : gapEnd (x.timesAt a) r ≤ t :=
    (gapEnd_le_of_mem_closure hrs hs).trans (ENNReal.coe_le_coe.2 hst)
  obtain ⟨h1, h2, -⟩ := gap_transfer hxy hr.1 hend
  exact ⟨⟨h1, by rw [h2]; exact hr.2⟩, hrs⟩

/-- If two paths agree up to `t`, a long gap of the first one that ends by `t` has the same rank for
the second one. -/
private lemma nth_transfer [T1Space S] {x y : CadlagPath S} {t : ℝ≥0} (hxy : ∀ r ≤ t, x.1 r = y.1 r) {s h : ℝ≥0} {n : ℕ}
    (hs : nthLongGapStart (x.timesAt a) h n = s) (hle : gapEnd (x.timesAt a) s ≤ t) :
    nthLongGapStart (y.timesAt a) h n = s := by
  rw [GapRanks.nth_eq_coe_iff] at hs ⊢
  obtain ⟨hlong, hrank⟩ := hs
  obtain ⟨h1, h2, -⟩ := gap_transfer hxy hlong.1 hle
  have hst : s ≤ t := ENNReal.coe_le_coe.1 (hlong.1.2.le.trans hle)
  refine ⟨⟨h1, by rw [h2]; exact hlong.2⟩, ?_⟩
  rw [← hrank]
  exact congrArg Set.encard ((long_transfer (fun r hr ↦ (hxy r hr).symm) hst h1.1 h).antisymm
    (long_transfer hxy hst hlong.1.1 h))

/-- If two paths agree up to `t`, they have the same excursion counts at every time `r ≤ t`. -/
private lemma excursionCount_transfer [T1Space S] {x y : CadlagPath S} {t : ℝ≥0} (hxy : ∀ r ≤ t, x.1 r = y.1 r) {r : ℝ≥0∞}
    (hr : r ≤ t) (A : Set (CadlagPath S)) : x.excursionCount a r A = y.excursionCount a r A := by
  have hsub : ∀ {x y : CadlagPath S}, (∀ r ≤ t, x.1 r = y.1 r) →
      {s ∈ gapStarts (x.timesAt a) | gapEnd (x.timesAt a) s ≤ r ∧ x.excursionFrom a s ∈ A} ⊆
        {s ∈ gapStarts (y.timesAt a) | gapEnd (y.timesAt a) s ≤ r ∧ y.excursionFrom a s ∈ A} := by
    rintro x y hxy s ⟨hs, hle, hmem⟩
    obtain ⟨h1, h2, h3⟩ := gap_transfer hxy hs (hle.trans hr)
    exact ⟨h1, by rwa [h2], by rwa [h3]⟩
  exact congrArg Set.encard ((hsub hxy).antisymm (hsub fun r hr ↦ (hxy r hr).symm))

end Paths

section Observations

variable {S : Type*} [TopologicalSpace S] {a : S} [PolishSpace S] [MeasurableSpace S] [BorelSpace S]

/-- The entry process of a random path is measurable for the completion of the probability measure.
-/
private lemma nullMeasurable_entryTime {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → CadlagPath S} (hX : AEMeasurable X P) : NullMeasurable (fun ω ↦ entryTime ((X ω).timesAt a)) P := by
  have hmk : NullMeasurable (fun ω ↦ entryTime ((hX.mk X ω).timesAt a)) P := by
    intro B hB
    have hprob : IsProbabilityMeasure (P.map (hX.mk X)) :=
      (Measure.isProbabilityMeasure_map_iff hX.measurable_mk.aemeasurable).2 inferInstance
    exact (nullMeasurableSet_entryTime (a := a) (P.map (hX.mk X)) hB).preimage
      (hX.measurable_mk.quasiMeasurePreserving P)
  refine hmk.congr ?_
  filter_upwards [hX.ae_eq_mk] with ω hω
  rw [hω]

section Completion

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → CadlagPath S}

/-- The right end of the gap after a random time is measurable for the completion of the probability
measure. -/
theorem GapObservations.aemeasurable_gapEnd (hX : AEMeasurable X P) {s : Ω → ℝ≥0} (hs : AEMeasurable s P) :
    AEMeasurable (fun ω ↦ gapEnd ((X ω).timesAt a) (s ω)) P := by
  have he := nullMeasurable_entryTime (a := a) hX
  exact NullMeasurable.aemeasurable (measurable_gapEnd_of_entry (Ω := NullMeasurableSpace Ω P) he hs.nullMeasurable)

/-- The excursion from a random time is measurable for the completion of the probability measure. No
gap needs to start at this time. -/
theorem GapObservations.aemeasurable_excursionFrom (hX : AEMeasurable X P) {s : Ω → ℝ≥0} (hs : AEMeasurable s P) :
    AEMeasurable (fun ω ↦ (X ω).excursionFrom a (s ω)) P := by
  have : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have he := nullMeasurable_entryTime (a := a) hX
  exact NullMeasurable.aemeasurable (measurable_excursionFrom_of_entry (Ω := NullMeasurableSpace Ω P)
    hX.nullMeasurable he hs.nullMeasurable)

/-- The number of the excursions of a random path that are in a Borel set and are completed by the
time `t ∈ [0, ∞]` is measurable for the completion of the probability measure. -/
theorem GapObservations.aemeasurable_count (hX : AEMeasurable X P) (t : ℝ≥0∞) {A : Set (CadlagPath S)}
    (hA : MeasurableSet A) : AEMeasurable (fun ω ↦ (X ω).excursionCount a t A) P := by
  have he := nullMeasurable_entryTime (a := a) hX
  exact NullMeasurable.aemeasurable (measurable_count_of_entry (Ω := NullMeasurableSpace Ω P)
    hX.nullMeasurable he measurable_const hA)

/-- The number of the excursions of a random path that are longer than `h` and are completed by the
time `t ∈ [0, ∞]` is measurable for the completion of the probability measure. For `t = ∞` it is
`longExcursionCount`. -/
theorem GapObservations.aemeasurable_longCount (hX : AEMeasurable X P) (h : ℝ≥0) (t : ℝ≥0∞) :
    AEMeasurable (fun ω ↦ (X ω).excursionCount a t (longExcursions a h)) P := by
  simp_rw [MarkMeasure.excursionCount_longExcursions_eq_longCount]
  exact NullMeasurable.aemeasurable ((MarkMeasure.measurable_longCount h t).comp_nullMeasurable
    (nullMeasurable_entryTime hX))

/-- The left end, the right end and the excursion of the gap number `n` among the gaps longer than
`h` are measurable for the completion of the probability measure. If there is no such gap, both ends
are `∞`, and the excursion has the default value of `nthLongExcursion`. -/
theorem GapObservations.aemeasurable_nth (hX : AEMeasurable X P) (h : ℝ≥0) (n : ℕ) :
    AEMeasurable (fun ω ↦ nthLongGapStart ((X ω).timesAt a) h n) P ∧
      AEMeasurable (fun ω ↦ if nthLongGapStart ((X ω).timesAt a) h n = ⊤ then ⊤ else
        gapEnd ((X ω).timesAt a) (nthLongGapStart ((X ω).timesAt a) h n).toNNReal) P ∧
      AEMeasurable (fun ω ↦ (X ω).nthLongExcursion a h n) P := by
  have he := nullMeasurable_entryTime (a := a) hX
  have hnth : NullMeasurable (fun ω ↦ nthLongGapStart ((X ω).timesAt a) h n) P :=
    measurable_nth_of_entry (Ω := NullMeasurableSpace Ω P) (fun ω ↦ timesAt_rightClosed (X ω) a) he h n
  have h1 : AEMeasurable (fun ω ↦ nthLongGapStart ((X ω).timesAt a) h n) P := NullMeasurable.aemeasurable hnth
  refine ⟨h1, ?_, GapObservations.aemeasurable_excursionFrom hX h1.ennreal_toNNReal⟩
  exact NullMeasurable.aemeasurable (Measurable.ite (α := NullMeasurableSpace Ω P) (hnth (measurableSet_singleton ⊤))
    measurable_const (measurable_gapEnd_of_entry (Ω := NullMeasurableSpace Ω P) he
      (ENNReal.measurable_toNNReal.comp hnth)))

end Completion

/-! ### Observations at a fixed time of a complete filtration -/

section Filtration

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {X : Ω → CadlagPath S}

omit [PolishSpace S] [BorelSpace S] in
/-- The path stopped at `t` is measurable at the time `t`. -/
private lemma measurable_stopAt (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ stopAt t (X ω) := by
  exact measurable_cadlagPath_of_eval (mΩ := 𝓕 t) fun u ↦ (hX (min u t)).mono (𝓕.mono (min_le_right u t)) le_rfl

/-- The entry process of the path stopped at `t` is measurable at the time `t`, if the filtration is
complete. -/
private lemma measurable_entryTime_stopAt (h𝓕 : 𝓕.IsCompleteFor P) (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ entryTime ((stopAt t (X ω)).timesAt a) := by
  intro B hB
  have hprob : IsProbabilityMeasure (P.trim (𝓕.le t)) :=
    ⟨by rw [trim_measurableSet_eq (𝓕.le t) MeasurableSet.univ, measure_univ]⟩
  exact Kallenberg.Internal.Martingale.measurableSet_of_nullMeasurableSet_trim h𝓕 t
    (nullMeasurable_entryTime (m := 𝓕 t) (P := P.trim (𝓕.le t)) (measurable_stopAt hX t).aemeasurable hB)

/-- The number of the excursions in a Borel set that are completed by a random time `r ≤ t`, where
`r` is known at the time `t`, is known at the time `t`. -/
theorem GapObservations.measurable_count_before (h𝓕 : 𝓕.IsCompleteFor P) (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t) (t : ℝ≥0)
    {r : Ω → ℝ≥0} (hr : Measurable[𝓕 t] r) (hrt : ∀ ω, r ω ≤ t) {A : Set (CadlagPath S)} (hA : MeasurableSet A) :
    Measurable[𝓕 t] fun ω ↦ (X ω).excursionCount a (r ω) A := by
  simp_rw [fun ω ↦ excursionCount_transfer (a := a) (stopAt_apply (t := t) (X ω)) (ENNReal.coe_le_coe.2 (hrt ω)) A]
  exact measurable_count_of_entry (mΩ := 𝓕 t) (measurable_stopAt hX t) (measurable_entryTime_stopAt h𝓕 hX t)
    (measurable_coe_nnreal_ennreal.comp hr) hA

/-- [kallenberg2021], before Proposition 29.12: the process `t ↦ η_t` is adapted: for a measurable
set `A` of paths, the number of excursions in `A` completed at the time `t` is `𝓕 t`-measurable. The
completeness of the filtration is used. -/
theorem measurable_excursionCount {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {X : Ω → CadlagPath S} (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t) (t : ℝ≥0)
    {A : Set (CadlagPath S)} (hA : MeasurableSet A) : Measurable[𝓕 t] fun ω ↦ (X ω).excursionCount a t A :=
  GapObservations.measurable_count_before h𝓕 hX t measurable_const (fun _ ↦ le_rfl) hA

/-- The number of the excursions longer than `h` that are completed by the time `t` is known at the
time `t`, if the filtration is complete. -/
theorem GapObservations.measurable_completed_long (h𝓕 : 𝓕.IsCompleteFor P) (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t)
    (h t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ (X ω).excursionCount a t (longExcursions a h) := by
  simp_rw [fun ω ↦ excursionCount_transfer (a := a) (stopAt_apply (t := t) (X ω)) le_rfl (longExcursions a h),
    MarkMeasure.excursionCount_longExcursions_eq_longCount]
  exact (MarkMeasure.measurable_longCount h t).comp (measurable_entryTime_stopAt h𝓕 hX t)

/-- The following event is known at the time `t`, if the filtration is complete: the gap number `n`
among the gaps longer than `h` exists and ends by the time `t`, its left end is in the Borel set
`B`, its right end is in the Borel set `E`, and its excursion is in the Borel set `A`. -/
theorem GapObservations.measurable_rank_completed (h𝓕 : 𝓕.IsCompleteFor P) (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t)
    (h t : ℝ≥0) (n : ℕ) {B : Set ℝ≥0} (hB : MeasurableSet B) {E : Set ℝ≥0∞} (hE : MeasurableSet E)
    {A : Set (CadlagPath S)} (hA : MeasurableSet A) :
    MeasurableSet[𝓕 t] {ω | nthLongGapStart ((X ω).timesAt a) h n ≠ ⊤ ∧
      gapEnd ((X ω).timesAt a) (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ≤ t ∧
      (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ∈ B ∧
      gapEnd ((X ω).timesAt a) (nthLongGapStart ((X ω).timesAt a) h n).toNNReal ∈ E ∧
      (X ω).nthLongExcursion a h n ∈ A} := by
  let T : CadlagPath S → Prop := fun x ↦ nthLongGapStart (x.timesAt a) h n ≠ ⊤ ∧
    gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal ≤ t ∧
    (nthLongGapStart (x.timesAt a) h n).toNNReal ∈ B ∧
    gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal ∈ E ∧ x.nthLongExcursion a h n ∈ A
  have htransfer : ∀ {x y : CadlagPath S}, (∀ r ≤ t, x.1 r = y.1 r) → T x → T y := by
    rintro x y hxy ⟨hne, hle, hsB, hsE, hsA⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ≥0∞) = nthLongGapStart (x.timesAt a) h n := ⟨_, ENNReal.coe_toNNReal hne⟩
    unfold CadlagPath.nthLongExcursion at hsA
    rw [← hs, ENNReal.toNNReal_coe] at hle hsB hsE hsA
    obtain ⟨-, h2, h3⟩ := gap_transfer hxy (GapRanks.nth_eq_coe_iff.1 hs.symm).1.1 hle
    have hy := nth_transfer hxy hs.symm hle
    dsimp only [T]
    unfold CadlagPath.nthLongExcursion
    rw [hy, ENNReal.toNNReal_coe, h2, h3]
    exact ⟨ENNReal.coe_ne_top, hle, hsB, hsE, hsA⟩
  have hset : {ω | T (X ω)} = {ω | T (stopAt t (X ω))} := by
    ext ω
    exact ⟨htransfer (stopAt_apply (X ω)), htransfer fun r hr ↦ (stopAt_apply (X ω) r hr).symm⟩
  change MeasurableSet[𝓕 t] {ω | T (X ω)}
  rw [hset]
  have hx := measurable_stopAt hX t
  have he := measurable_entryTime_stopAt (a := a) h𝓕 hX t
  have hnth : Measurable[𝓕 t] fun ω ↦ nthLongGapStart ((stopAt t (X ω)).timesAt a) h n :=
    measurable_nth_of_entry (mΩ := 𝓕 t) (fun ω ↦ timesAt_rightClosed (stopAt t (X ω)) a) he h n
  have hs : Measurable[𝓕 t] fun ω ↦ (nthLongGapStart ((stopAt t (X ω)).timesAt a) h n).toNNReal :=
    ENNReal.measurable_toNNReal.comp hnth
  have hend := measurable_gapEnd_of_entry (mΩ := 𝓕 t) he hs
  have hexc := measurable_excursionFrom_of_entry (mΩ := 𝓕 t) hx he hs
  exact (hnth (measurableSet_singleton ⊤)).compl.inter ((hend measurableSet_Iic).inter ((hs hB).inter
    ((hend hE).inter (hexc hA))))

/-- For a random time `r ≤ t` known at the time `t`, the event that some gap longer than `h` ends by
the time `r` is known at the time `t`, if the filtration is complete. The random time `r` need not
be optional. -/
theorem GapObservations.measurable_completed_before (h𝓕 : 𝓕.IsCompleteFor P) (hX : Adapted 𝓕 fun t ω ↦ (X ω).1 t)
    (h t : ℝ≥0) {r : Ω → ℝ≥0} (hr : Measurable[𝓕 t] r) (hrt : ∀ ω, r ω ≤ t) :
    MeasurableSet[𝓕 t] {ω | ∃ s ∈ longGapStarts ((X ω).timesAt a) h, gapEnd ((X ω).timesAt a) s ≤ r ω} := by
  have htransfer : ∀ {x y : CadlagPath S} {u : ℝ≥0}, u ≤ t → (∀ r ≤ t, x.1 r = y.1 r) →
      (∃ s ∈ longGapStarts (x.timesAt a) h, gapEnd (x.timesAt a) s ≤ u) →
        ∃ s ∈ longGapStarts (y.timesAt a) h, gapEnd (y.timesAt a) s ≤ u := by
    rintro x y u hu hxy ⟨s, hs, hle⟩
    obtain ⟨h1, h2, -⟩ := gap_transfer hxy hs.1 (hle.trans (ENNReal.coe_le_coe.2 hu))
    exact ⟨s, ⟨h1, by rw [h2]; exact hs.2⟩, by rwa [h2]⟩
  have hset : {ω | ∃ s ∈ longGapStarts ((X ω).timesAt a) h, gapEnd ((X ω).timesAt a) s ≤ r ω} =
      {ω | ∃ s ∈ longGapStarts ((stopAt t (X ω)).timesAt a) h, gapEnd ((stopAt t (X ω)).timesAt a) s ≤ r ω} := by
    ext ω
    exact ⟨htransfer (hrt ω) (stopAt_apply (X ω)),
      htransfer (hrt ω) fun r hr ↦ (stopAt_apply (X ω) r hr).symm⟩
  rw [hset]
  exact measurableSet_exists_long_of_entry (mΩ := 𝓕 t) (measurable_entryTime_stopAt h𝓕 hX t)
    (measurable_coe_nnreal_ennreal.comp hr) h

end Filtration

end Observations

end Kallenberg.Internal.LocalTime
