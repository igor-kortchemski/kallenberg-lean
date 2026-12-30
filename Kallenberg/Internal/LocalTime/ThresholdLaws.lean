/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.MarkTests
public import Kallenberg.Internal.LocalTime.CriticalLength
public import Kallenberg.Internal.LocalTime.LastReturn
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.LocalTime.GapObservations
public import Kallenberg.Internal.LocalTime.GapRanks
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.VisitRestart
import all Kallenberg.Internal.LocalTime.LastReturn
import all Kallenberg.Internal.LocalTime.LawScaling
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Probability.ConditionalProbability
import Mathlib.Order.Disjointed

/-! # Auxiliary results: Conditioning and gluing the first marks

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionIntensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

section ThresholdLaws

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  {a : S} {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)}

/-- The measurable threshold set `{u | h < lifetime a u}` on the path space. -/
private def thresholdSet (a : S) (h : ℝ≥0) : Set (CadlagPath S) :=
  {u | (h : ℝ≥0∞) < lifetime a u}

private lemma measurableSet_thresholdSet (a : S) (h : ℝ≥0) :
    MeasurableSet (thresholdSet a h) :=
  measurableSet_lt measurable_const (measurable_lifetime a)

/-- The first excursion longer than `h`. -/
private noncomputable def firstMark (a : S) (h : ℝ≥0) (X : Ω → CadlagPath S) : Ω → CadlagPath S :=
  fun ω ↦ (X ω).nthLongExcursion a h 0

private lemma measurable_firstMark [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h : ℝ≥0) :
    Measurable (firstMark a h X) := by
  have : P.IsComplete := h𝓕.isComplete
  have hXm : Measurable X := measurable_path hX.adapted
  have hY : AEMeasurable (fun ω ↦ (X ω).nthLongExcursion a h 0) P :=
    (GapObservations.aemeasurable_nth hXm.aemeasurable h 0).2.2
  exact aemeasurable_iff_measurable.mp hY

private lemma ae_first_mem_longExcursions [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    {h : ℝ≥0} (hh : 0 < h) (hlt : (h : ℝ≥0∞) < criticalExcursionLength a X P) :
    ∀ᵐ ω ∂P, firstMark a h X ω ∈ longExcursions a h := by
  have hnotzero : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0 := by
    intro hz
    have hle := (zero_count_iff_le (X := X) hh).mp hz
    exact not_lt_of_ge hle hlt
  have hpos := LastReturn.ae_pos_count h𝓕 hX h0 hnotzero
  filter_upwards [hpos] with ω hω
  let C : Set ℝ≥0 := (X ω).timesAt a
  have hcard : (0 : ℕ∞) < (longGapStarts C h).encard := by
    rw [← longExcursionCount_eq_encard]
    exact hω
  have hsne : nthLongGapStart C h 0 ≠ ⊤ :=
    (GapRanks.nth_ne_top_iff_of_pos hh).mpr hcard
  let s : ℝ≥0 := (nthLongGapStart C h 0).toNNReal
  have hsc : (s : ℝ≥0∞) = nthLongGapStart C h 0 := ENNReal.coe_toNNReal hsne
  have hslong : s ∈ longGapStarts C h := (GapRanks.nth_eq_coe_iff.mp hsc.symm).1
  have hp := (excursionFrom_mem_excursionPaths hslong.1).1
  have hsum := (excursionFrom_mem_excursionPaths hslong.1).2
  have hlen : (h : ℝ≥0∞) < ((X ω).excursionFrom a s).excursionLength a := by
    have hlt' : (s : ℝ≥0∞) + (h : ℝ≥0∞) <
        (s : ℝ≥0∞) + ((X ω).excursionFrom a s).excursionLength a := by
      rw [hsum]
      exact hslong.2
    exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp hlt'
  change (X ω).excursionFrom a s ∈ longExcursions a h
  refine (mem_longExcursions_iff (a := a) (h := h) (u := (X ω).excursionFrom a s)).mpr ⟨?_, ?_⟩
  · rw [lifetime_eq_excursionLength hp]
    exact hlen
  · intro s' t hp0 hst hs'a
    have hle : ((X ω).excursionFrom a s).excursionLength a ≤ (s' : ℝ≥0∞) := by
      dsimp [CadlagPath.excursionLength, gapEnd]
      exact sInf_le ⟨s', ⟨hp0, hs'a⟩, rfl⟩
    exact hp.2 t (hle.trans (ENNReal.coe_le_coe.mpr hst.le))

private lemma measure_thresholdSet_firstMark_eq_one [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    {h : ℝ≥0} (hh : 0 < h) (hlt : (h : ℝ≥0∞) < criticalExcursionLength a X P) :
    (P.map (firstMark a h X)) (thresholdSet a h) = 1 := by
  have hY : Measurable (firstMark a h X) := measurable_firstMark h𝓕 hX h
  rw [Measure.map_apply hY (measurableSet_thresholdSet a h)]
  have hae : ∀ᵐ ω ∂P, firstMark a h X ω ∈ longExcursions a h :=
    ae_first_mem_longExcursions h𝓕 hX h0 hh hlt
  have hae' : ∀ᵐ ω ∂P, firstMark a h X ω ∈ thresholdSet a h :=
    hae.mono fun ω hω => ((mem_longExcursions_iff (a := a) (h := h)
      (u := firstMark a h X ω)).mp hω).1
  have hsetm : MeasurableSet {ω | firstMark a h X ω ∈ thresholdSet a h} :=
    (measurableSet_thresholdSet a h).preimage hY
  have h := (ae_iff_measure_eq hsetm.nullMeasurableSet).mp hae'
  simpa [Set.preimage] using h

private lemma measure_longExcursions_firstMark_eq_one [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    {h : ℝ≥0} (hh : 0 < h) (hlt : (h : ℝ≥0∞) < criticalExcursionLength a X P) :
    (P.map (firstMark a h X)) (longExcursions a h) = 1 := by
  have hY : Measurable (firstMark a h X) := measurable_firstMark h𝓕 hX h
  have hDnull : NullMeasurableSet (longExcursions a h) (P.map (firstMark a h X)) :=
    nullMeasurableSet_longExcursions h (P.map (firstMark a h X))
  rw [Measure.map_apply₀ hY.aemeasurable hDnull]
  have hae : ∀ᵐ ω ∂P, firstMark a h X ω ∈ longExcursions a h :=
    ae_first_mem_longExcursions h𝓕 hX h0 hh hlt
  have hpre : NullMeasurableSet {ω | firstMark a h X ω ∈ longExcursions a h} P :=
    hDnull.preimage (hY.quasiMeasurePreserving P)
  have h := (ae_iff_measure_eq hpre).mp hae
  simpa [Set.preimage] using h

section Deterministic

variable {S : Type*} [TopologicalSpace S] {a : S}

private lemma longGapStarts_shift_iff {x : CadlagPath S} {u : ℝ≥0} (hu : x.1 u = a)
    (h : ℝ≥0) (r : ℝ≥0) :
    r ∈ longGapStarts ((x.shift u).timesAt a) h ↔
      u + r ∈ longGapStarts (x.timesAt a) h := by
  have hsh := shift_gaps (a := a) (x := x) (u := u) hu
  constructor
  · intro hr
    have hgs : u + r ∈ gapStarts (x.timesAt a) := (hsh.2.1 r).mp hr.1
    refine ⟨hgs, ?_⟩
    have hend := (hsh.2.2.1 r hr.1).1
    have hlt : (r : ℝ≥0∞) + (h : ℝ≥0∞) <
        gapEnd ((x.shift u).timesAt a) r := hr.2
    calc
      ((u + r : ℝ≥0) : ℝ≥0∞) + (h : ℝ≥0∞)
          = (u : ℝ≥0∞) + ((r : ℝ≥0∞) + (h : ℝ≥0∞)) := by
              rw [ENNReal.coe_add, add_assoc]
      _ < (u : ℝ≥0∞) + gapEnd ((x.shift u).timesAt a) r :=
              ENNReal.add_lt_add_left ENNReal.coe_ne_top hlt
      _ = gapEnd (x.timesAt a) (u + r) := hend.symm
  · intro hr
    have hgs : r ∈ gapStarts ((x.shift u).timesAt a) := by
      rw [hsh.2.1 r]
      exact hr.1
    refine ⟨hgs, ?_⟩
    have hend := (hsh.2.2.1 r hgs).1
    have hlt := hr.2
    rw [hend] at hlt
    have hlt' : (u : ℝ≥0∞) + ((r : ℝ≥0∞) + (h : ℝ≥0∞)) <
        (u : ℝ≥0∞) + gapEnd ((x.shift u).timesAt a) r := by
      rwa [← add_assoc, ← ENNReal.coe_add]
    exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp hlt'

private lemma nthLongExcursion_succ_eq_shift {x : CadlagPath S} {h u : ℝ≥0} {n : ℕ}
    (hh : 0 < h) (huC : x.1 u = a)
    (hu : (u : ℝ≥0∞) =
      gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h n).toNNReal)
    (hn : nthLongGapStart (x.timesAt a) h n ≠ ⊤)
    (hn' : nthLongGapStart (x.timesAt a) h (n + 1) ≠ ⊤) :
    x.nthLongExcursion a h (n + 1) = (x.shift u).nthLongExcursion a h 0 := by
  let C : Set ℝ≥0 := x.timesAt a
  let A : Set ℝ≥0 := longGapStarts C h
  let s : ℝ≥0 := (nthLongGapStart C h n).toNNReal
  let s' : ℝ≥0 := (nthLongGapStart C h (n + 1)).toNNReal
  have hsc : (s : ℝ≥0∞) = nthLongGapStart C h n := ENNReal.coe_toNNReal hn
  have hs'c : (s' : ℝ≥0∞) = nthLongGapStart C h (n + 1) := ENNReal.coe_toNNReal hn'
  have hsA : s ∈ A ∧ (A ∩ Set.Iio s).encard = n := by
    simpa [A] using GapRanks.nth_eq_coe_iff.mp hsc.symm
  have hs'A : s' ∈ A ∧ (A ∩ Set.Iio s').encard = n + 1 := by
    simpa [A] using GapRanks.nth_eq_coe_iff.mp hs'c.symm
  have hss' : s < s' := by
    have hlt := GapRanks.nth_lt_succ_of_pos hh hn'
    rw [← hsc, ← hs'c] at hlt
    exact ENNReal.coe_lt_coe.mp hlt
  have hu_eq : (u : ℝ≥0∞) = gapEnd C s := by simpa [C, s] using hu
  have hus' : u ≤ s' := by
    have hle : (u : ℝ≥0∞) ≤ (s' : ℝ≥0∞) := by
      rw [hu_eq]
      exact gapEnd_le_of_mem_closure hss' hs'A.1.1.1
    exact ENNReal.coe_le_coe.mp hle
  let r : ℝ≥0 := s' - u
  have hur : u + r = s' := add_tsub_cancel_of_le hus'
  have hr_long : r ∈ longGapStarts ((x.shift u).timesAt a) h := by
    rw [longGapStarts_shift_iff huC h r, hur]
    exact hs'A.1
  have hr_rank0 : (longGapStarts ((x.shift u).timesAt a) h ∩ Set.Iio r).encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro r0 hr0
    have hr0_long : r0 ∈ longGapStarts ((x.shift u).timesAt a) h := hr0.1
    have hr0_lt : r0 < r := hr0.2
    have ht_long : u + r0 ∈ A := (longGapStarts_shift_iff huC h r0).mp hr0_long
    have ht_lt : u + r0 < s' := by
      have : u + r0 < u + r := add_lt_add_right hr0_lt u
      rwa [hur] at this
    have hs_lt_t : s < u + r0 := by
      have hsu : (s : ℝ≥0∞) < (u : ℝ≥0∞) := by
        rw [hu_eq]
        exact lt_of_le_of_lt (le_add_right le_rfl) hsA.1.2
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mp hsu) (le_add_right le_rfl)
    have hfin : (A ∩ Set.Iio s').Finite :=
      (GapRanks.finite_longGapStarts_Iic hh s').subset (fun y hy => ⟨hy.1, le_of_lt hy.2⟩)
    have hIic_card : (A ∩ Set.Iic s).encard = ((n + 1 : ℕ) : ℕ∞) := by
      have hdisj : Disjoint (A ∩ Set.Iio s) ({s} : Set ℝ≥0) := by
        rw [Set.disjoint_left]
        intro y hy hys
        rw [Set.mem_singleton_iff] at hys
        exact absurd hys (ne_of_lt hy.2)
      have hunion : A ∩ Set.Iic s = (A ∩ Set.Iio s) ∪ {s} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio, Set.mem_union,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨hyA, hys⟩
          rcases lt_or_eq_of_le hys with hlt | heq
          · exact Or.inl ⟨hyA, hlt⟩
          · exact Or.inr heq
        · rintro (⟨hyA, hlt⟩ | heq)
          · exact ⟨hyA, hlt.le⟩
          · exact ⟨heq.symm ▸ hsA.1, heq.le⟩
      rw [hunion, Set.encard_union_eq hdisj, Set.encard_singleton, hsA.2]
      rw [Nat.cast_add, Nat.cast_one]
    have hsub : A ∩ Set.Iic s ⊆ A ∩ Set.Iio s' := by
      intro y hy
      exact ⟨hy.1, lt_of_le_of_lt hy.2 hss'⟩
    have hproper : A ∩ Set.Iic s ⊂ A ∩ Set.Iio s' := by
      refine ⟨hsub, ?_⟩
      intro hrev
      have ht_in : u + r0 ∈ A ∩ Set.Iio s' := ⟨ht_long, ht_lt⟩
      exact not_lt_of_ge (hrev ht_in).2 hs_lt_t
    have hfinIic : (A ∩ Set.Iic s).Finite :=
      (GapRanks.finite_longGapStarts_Iic hh s).subset (fun y hy => ⟨hy.1, hy.2⟩)
    have hltcard := hfinIic.encard_lt_encard hproper
    rw [hIic_card, hs'A.2] at hltcard
    exact (lt_irrefl _ hltcard).elim
  have hr_eq : nthLongGapStart ((x.shift u).timesAt a) h 0 = (r : ℝ≥0∞) :=
    GapRanks.nth_eq_coe_iff.mpr ⟨hr_long, hr_rank0⟩
  have hL : x.nthLongExcursion a h (n + 1) = x.excursionFrom a s' := by
    rw [CadlagPath.nthLongExcursion, ← hs'c, ENNReal.toNNReal_coe]
  have hR : (x.shift u).nthLongExcursion a h 0 = (x.shift u).excursionFrom a r := by
    rw [CadlagPath.nthLongExcursion, hr_eq, ENNReal.toNNReal_coe]
  rw [hL, hR]
  have hsh := shift_gaps (a := a) (x := x) (u := u) huC
  have heq : x.excursionFrom a (u + r) = (x.shift u).excursionFrom a r :=
    (hsh.2.2.1 r hr_long.1).2
  rwa [hur] at heq

private lemma nthLongExcursion_zero_eq_of_mem_thresholdSet {x : CadlagPath S} {h k : ℝ≥0}
    (hhk : h ≤ k) (h0h : nthLongGapStart (x.timesAt a) h 0 ≠ ⊤)
    (hmem : x.nthLongExcursion a h 0 ∈ thresholdSet a k) :
    x.nthLongExcursion a k 0 = x.nthLongExcursion a h 0 := by
  let C : Set ℝ≥0 := x.timesAt a
  let s : ℝ≥0 := (nthLongGapStart C h 0).toNNReal
  have hsc : (s : ℝ≥0∞) = nthLongGapStart C h 0 := ENNReal.coe_toNNReal h0h
  have hsA : s ∈ longGapStarts C h ∧ (longGapStarts C h ∩ Set.Iio s).encard = 0 := by
    simpa [C] using GapRanks.nth_eq_coe_iff.mp hsc.symm
  have hY : x.nthLongExcursion a h 0 = x.excursionFrom a s := by
    rw [CadlagPath.nthLongExcursion, ← hsc, ENNReal.toNNReal_coe]
  have hma := hmem
  rw [hY] at hma
  have hexc := excursionFrom_mem_excursionPaths hsA.1.1
  have hLgt : (k : ℝ≥0∞) < (x.excursionFrom a s).excursionLength a := by
    have hl : (k : ℝ≥0∞) < lifetime a (x.excursionFrom a s) := hma
    rwa [lifetime_eq_excursionLength hexc.1] at hl
  have hs_long_k : s ∈ longGapStarts C k := by
    refine ⟨hsA.1.1, ?_⟩
    have hsum := hexc.2
    have hlt : (s : ℝ≥0∞) + (k : ℝ≥0∞) <
        (s : ℝ≥0∞) + (x.excursionFrom a s).excursionLength a :=
      ENNReal.add_lt_add_left ENNReal.coe_ne_top hLgt
    rwa [hsum] at hlt
  have hrank0 : (longGapStarts C k ∩ Set.Iio s).encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro t ht
    have htk : t ∈ longGapStarts C h := by
      refine ⟨ht.1.1, ?_⟩
      exact lt_of_le_of_lt (by
        simpa [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr (add_le_add_left hhk t)) ht.1.2
    have hmemA : t ∈ longGapStarts C h ∩ Set.Iio s := ⟨htk, ht.2⟩
    have hempty : longGapStarts C h ∩ Set.Iio s = ∅ := Set.encard_eq_zero.mp hsA.2
    rw [hempty] at hmemA
    exact hmemA
  have hnk : nthLongGapStart C k 0 = (s : ℝ≥0∞) :=
    GapRanks.nth_eq_coe_iff.mpr ⟨hs_long_k, hrank0⟩
  have hYk : x.nthLongExcursion a k 0 = x.excursionFrom a s := by
    rw [CadlagPath.nthLongExcursion, hnk, ENNReal.toNNReal_coe]
  rw [hYk, hY]

private lemma nthLongExcursion_zero_eq_shift_of_not_mem_thresholdSet {x : CadlagPath S} {h k u : ℝ≥0}
    (hhk : h ≤ k) (h0h : nthLongGapStart (x.timesAt a) h 0 ≠ ⊤)
    (h0k : nthLongGapStart (x.timesAt a) k 0 ≠ ⊤)
    (hu : (u : ℝ≥0∞) = gapEnd (x.timesAt a) (nthLongGapStart (x.timesAt a) h 0).toNNReal)
    (huC : x.1 u = a)
    (hnot : x.nthLongExcursion a h 0 ∉ thresholdSet a k) :
    x.nthLongExcursion a k 0 = (x.shift u).nthLongExcursion a k 0 := by
  let C : Set ℝ≥0 := x.timesAt a
  let sh : ℝ≥0 := (nthLongGapStart C h 0).toNNReal
  let sk : ℝ≥0 := (nthLongGapStart C k 0).toNNReal
  have hshc : (sh : ℝ≥0∞) = nthLongGapStart C h 0 := ENNReal.coe_toNNReal h0h
  have hskc : (sk : ℝ≥0∞) = nthLongGapStart C k 0 := ENNReal.coe_toNNReal h0k
  have hshA : sh ∈ longGapStarts C h ∧ (longGapStarts C h ∩ Set.Iio sh).encard = 0 := by
    simpa [C] using GapRanks.nth_eq_coe_iff.mp hshc.symm
  have hskA : sk ∈ longGapStarts C k ∧ (longGapStarts C k ∩ Set.Iio sk).encard = 0 := by
    simpa [C] using GapRanks.nth_eq_coe_iff.mp hskc.symm
  have hsk_h : sk ∈ longGapStarts C h := by
    refine ⟨hskA.1.1, ?_⟩
    exact lt_of_le_of_lt (by
      simpa [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr (add_le_add_left hhk sk)) hskA.1.2
  have hsh_le_sk : sh ≤ sk := by
    by_contra hlt
    have hsk_lt : sk < sh := lt_of_not_ge hlt
    have hmem : sk ∈ longGapStarts C h ∩ Set.Iio sh := ⟨hsk_h, hsk_lt⟩
    have hempty : longGapStarts C h ∩ Set.Iio sh = ∅ := Set.encard_eq_zero.mp hshA.2
    rw [hempty] at hmem
    exact hmem
  have hsh_ne_sk : sh ≠ sk := by
    intro heq
    have hsh_hp : sh ∈ longGapStarts C h := hshA.1
    have hexc := excursionFrom_mem_excursionPaths hsh_hp.1
    have hY : x.nthLongExcursion a h 0 = x.excursionFrom a sh := by
      rw [CadlagPath.nthLongExcursion, ← hshc, ENNReal.toNNReal_coe]
    have hnot' : ¬ ((k : ℝ≥0∞) < lifetime a (x.excursionFrom a sh)) := by
      intro hlt
      exact hnot (by rw [hY]; exact hlt)
    have hnot_len : ¬ ((k : ℝ≥0∞) < (x.excursionFrom a sh).excursionLength a) := by
      rwa [lifetime_eq_excursionLength hexc.1] at hnot'
    have hsk_long : sk ∈ longGapStarts C k := heq ▸ hskA.1
    have hsum : (sh : ℝ≥0∞) + (x.excursionFrom a sh).excursionLength a =
        gapEnd C sh := by simpa [C] using hexc.2
    have hlt : (sh : ℝ≥0∞) + (k : ℝ≥0∞) <
        (sh : ℝ≥0∞) + (x.excursionFrom a sh).excursionLength a := by
      have hk := hsk_long.2
      rw [← heq] at hk
      rwa [← hsum] at hk
    exact hnot_len ((ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp hlt)
  have hsh_lt_sk : sh < sk := lt_of_le_of_ne hsh_le_sk hsh_ne_sk
  have huC_eq : (u : ℝ≥0∞) = gapEnd C sh := by simpa [C, sh] using hu
  have hu_le_sk : u ≤ sk := by
    have hle : (u : ℝ≥0∞) ≤ (sk : ℝ≥0∞) := by
      rw [huC_eq]
      exact gapEnd_le_of_mem_closure hsh_lt_sk hskA.1.1.1
    exact ENNReal.coe_le_coe.mp hle
  let r : ℝ≥0 := sk - u
  have hur : u + r = sk := add_tsub_cancel_of_le hu_le_sk
  have hr_long : r ∈ longGapStarts ((x.shift u).timesAt a) k := by
    rw [longGapStarts_shift_iff huC k r, hur]
    exact hskA.1
  have hr_rank0 : (longGapStarts ((x.shift u).timesAt a) k ∩ Set.Iio r).encard = 0 := by
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro r0 hr0
    have ht_long : u + r0 ∈ longGapStarts C k :=
      (longGapStarts_shift_iff huC k r0).mp hr0.1
    have ht_lt : u + r0 < sk := by
      have : u + r0 < u + r := add_lt_add_right hr0.2 u
      rwa [hur] at this
    have hmem : u + r0 ∈ longGapStarts C k ∩ Set.Iio sk := ⟨ht_long, ht_lt⟩
    have hempty : longGapStarts C k ∩ Set.Iio sk = ∅ := Set.encard_eq_zero.mp hskA.2
    rw [hempty] at hmem
    exact hmem
  have hr_eq : nthLongGapStart ((x.shift u).timesAt a) k 0 = (r : ℝ≥0∞) :=
    GapRanks.nth_eq_coe_iff.mpr ⟨hr_long, hr_rank0⟩
  have hL : x.nthLongExcursion a k 0 = x.excursionFrom a sk := by
    rw [CadlagPath.nthLongExcursion, ← hskc, ENNReal.toNNReal_coe]
  have hR : (x.shift u).nthLongExcursion a k 0 = (x.shift u).excursionFrom a r := by
    rw [CadlagPath.nthLongExcursion, hr_eq, ENNReal.toNNReal_coe]
  rw [hL, hR]
  have hsh := shift_gaps (a := a) (x := x) (u := u) huC
  have heq : x.excursionFrom a (u + r) = (x.shift u).excursionFrom a r :=
    (hsh.2.2.1 r hr_long.1).2
  rwa [hur] at heq

private lemma lifetime_firstMark_le_of_zero_longExcursions {x : CadlagPath S} {b h : ℝ≥0}
    (hbexists : nthLongGapStart (x.timesAt a) b 0 ≠ ⊤)
    (hzero : x.longExcursionCount a h = 0) :
    lifetime a (x.nthLongExcursion a b 0) ≤ h := by
  let C : Set ℝ≥0 := x.timesAt a
  let s : ℝ≥0 := (nthLongGapStart C b 0).toNNReal
  have hsc : (s : ℝ≥0∞) = nthLongGapStart C b 0 := ENNReal.coe_toNNReal hbexists
  have hsA : s ∈ longGapStarts C b ∧ (longGapStarts C b ∩ Set.Iio s).encard = 0 := by
    simpa [C] using GapRanks.nth_eq_coe_iff.mp hsc.symm
  have hY : x.nthLongExcursion a b 0 = x.excursionFrom a s := by
    rw [CadlagPath.nthLongExcursion, ← hsc, ENNReal.toNNReal_coe]
  have hzero' : longGapStarts C h = ∅ := by
    rw [longExcursionCount_eq_encard, Set.encard_eq_zero] at hzero
    exact hzero
  have hs_not_h : s ∉ longGapStarts C h := by rw [hzero']; exact Set.notMem_empty s
  have hgap_le : gapEnd C s ≤ ((s + h : ℝ≥0) : ℝ≥0∞) := by
    by_contra hlt
    rw [not_le] at hlt
    exact hs_not_h ⟨hsA.1.1, hlt⟩
  have hexc := excursionFrom_mem_excursionPaths hsA.1.1
  rw [hY, lifetime_eq_excursionLength hexc.1]
  have hsum : (s : ℝ≥0∞) + (x.excursionFrom a s).excursionLength a = gapEnd C s := by
    simpa [C] using hexc.2
  have hleE : (s : ℝ≥0∞) + (x.excursionFrom a s).excursionLength a ≤
      (s : ℝ≥0∞) + (h : ℝ≥0∞) := by
    rw [hsum]
    simpa [ENNReal.coe_add] using hgap_le
  exact (ENNReal.add_le_add_iff_left (a := (s : ℝ≥0∞)) ENNReal.coe_ne_top).mp hleE

private lemma endTime_ne_top_of_not_mem_thresholdSet {x : CadlagPath S} {h k : ℝ≥0} {n : ℕ}
    (hn : nthLongGapStart (x.timesAt a) h n ≠ ⊤)
    (hnot : x.nthLongExcursion a h n ∉ thresholdSet a k) :
    LastReturn.endTime a h n x ≠ ⊤ := by
  let C : Set ℝ≥0 := x.timesAt a
  let s : ℝ≥0 := (nthLongGapStart C h n).toNNReal
  have hsc : (s : ℝ≥0∞) = nthLongGapStart C h n := ENNReal.coe_toNNReal hn
  have hsA : s ∈ longGapStarts C h ∧ (longGapStarts C h ∩ Set.Iio s).encard = n := by
    simpa [C] using GapRanks.nth_eq_coe_iff.mp hsc.symm
  have hYeq : x.nthLongExcursion a h n = x.excursionFrom a s := by
    rw [CadlagPath.nthLongExcursion, ← hsc, ENNReal.toNNReal_coe]
  have hexc := excursionFrom_mem_excursionPaths hsA.1.1
  have hlife_le : lifetime a (x.excursionFrom a s) ≤ (k : ℝ≥0∞) := by
    have hnot' : ¬ ((k : ℝ≥0∞) < lifetime a (x.excursionFrom a s)) := by
      intro hlt
      exact hnot (by rw [hYeq]; exact hlt)
    exact le_of_not_gt hnot'
  have hlen_le : (x.excursionFrom a s).excursionLength a ≤ (k : ℝ≥0∞) := by
    rwa [lifetime_eq_excursionLength hexc.1] at hlife_le
  have hgap_ne : gapEnd C s ≠ ⊤ := by
    have hsum : (s : ℝ≥0∞) + (x.excursionFrom a s).excursionLength a = gapEnd C s := by
      simpa [C] using hexc.2
    rw [← hsum]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ne_top_of_le_ne_top ENNReal.coe_ne_top hlen_le⟩
  intro htop
  have hcases := (endTime_eq_top_iff (a := a) (x := x) (h := h) (n := n)).mp htop
  rcases hcases with h | h
  · exact hn (by simpa [C] using h)
  · exact hgap_ne (by simpa [C, s] using h)

private lemma longExcursions_eq_thresholdSet_inter_excursionPaths {S : Type*} [TopologicalSpace S]
    [T1Space S] {a : S} (h : ℝ≥0) :
    longExcursions a h = thresholdSet a h ∩ excursionPaths a := by
  ext u
  constructor
  · intro hu
    have hm := (mem_longExcursions_iff (a := a) (h := h) (u := u)).mp hu
    exact ⟨hm.1, hu.1⟩
  · rintro ⟨hlt, hp⟩
    refine (mem_longExcursions_iff (a := a) (h := h) (u := u)).mpr ⟨hlt, ?_⟩
    intro s t hs0 hst hsu
    have hlen : u.excursionLength a ≤ (s : ℝ≥0∞) := by
      dsimp [CadlagPath.excursionLength, gapEnd]
      exact sInf_le ⟨s, ⟨hs0, hsu⟩, rfl⟩
    exact hp.2 t (hlen.trans (ENNReal.coe_le_coe.mpr hst.le))

private lemma seqStep_le_self (k : ℝ≥0) (n : ℕ) : seqStep k n ≤ k := by
  dsimp [seqStep]
  exact div_le_self (by positivity : (0 : ℝ≥0) ≤ k) (by simp)

private lemma seqStep_antitone (k : ℝ≥0) : Antitone (seqStep k) := by
  intro i j hij
  dsimp [seqStep]
  apply div_le_div_of_nonneg_left (by positivity : (0 : ℝ≥0) ≤ k) (by positivity)
  exact_mod_cast Nat.succ_le_succ hij

private lemma seqStep_lt_critical {k : ℝ≥0} {crit : ℝ≥0∞} (hk : (k : ℝ≥0∞) < crit) (n : ℕ) :
    (seqStep k n : ℝ≥0∞) < crit :=
  lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (seqStep_le_self k n)) hk

private lemma exists_seqStep_le {k h : ℝ≥0} (hk : 0 < k) (hh : 0 < h) :
    ∃ n : ℕ, seqStep k n ≤ h := by
  have hpos : 0 < k / h := div_pos hk hh
  obtain ⟨n, hn⟩ := exists_nat_gt (k / h)
  have hle : k / h ≤ (n : ℝ≥0) + 1 := le_trans hn.le (le_add_right le_rfl)
  have hk_le : k ≤ h * ((n : ℝ≥0) + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hle hh.le
    rw [mul_comm h (k / h), div_mul_cancel₀ k hh.ne'] at hmul
    exact hmul
  refine ⟨n, ?_⟩
  dsimp [seqStep]
  rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (n : ℝ≥0) + 1)]
  simpa [mul_comm] using hk_le

end Deterministic

private lemma measure_thresholdSet_firstMark_eq_zero_of_le_critical [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    {b h : ℝ≥0} (hb : 0 < b) (hbh : (b : ℝ≥0∞) < criticalExcursionLength a X P)
    (hh : 0 < h) (hcrit : criticalExcursionLength a X P ≤ (h : ℝ≥0∞)) :
    (P.map (firstMark a b X)) (thresholdSet a h) = 0 := by
  have hY : Measurable (firstMark a b X) := measurable_firstMark h𝓕 hX b
  rw [Measure.map_apply hY (measurableSet_thresholdSet a h)]
  have hzeros : ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0 :=
    (zero_count_iff_le hh).mpr hcrit
  have hbexists : ∀ᵐ ω ∂P, nthLongGapStart ((X ω).timesAt a) b 0 ≠ ⊤ := by
    have hnotzero : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a b = 0 := by
      intro hz
      exact not_lt_of_ge ((zero_count_iff_le (X := X) hb).mp hz) hbh
    have hpos := LastReturn.ae_pos_count h𝓕 hX h0 hnotzero
    filter_upwards [hpos] with ω hω
    have hcard : (0 : ℕ∞) < (longGapStarts ((X ω).timesAt a) b).encard := by
      rw [← longExcursionCount_eq_encard]
      exact hω
    exact (GapRanks.nth_ne_top_iff_of_pos hb).mpr hcard
  have hae : ∀ᵐ ω ∂P, ¬ (firstMark a b X ω ∈ thresholdSet a h) := by
    filter_upwards [hzeros, hbexists] with ω hz hbe
    have hle := lifetime_firstMark_le_of_zero_longExcursions (a := a) (x := X ω) (b := b) (h := h)
      hbe hz
    intro hmem
    exact not_lt_of_ge hle hmem
  have h := ae_iff.mp hae
  simpa [Set.preimage] using h

private lemma measure_thresholdSet_firstMark_ne_zero [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    {h k : ℝ≥0} (hh : 0 < h) (hhk : h ≤ k)
    (hk : (k : ℝ≥0∞) < criticalExcursionLength a X P) :
    (P.map (firstMark a h X)) (thresholdSet a k) ≠ 0 := by
  intro hp0
  have hkpos : 0 < k := lt_of_lt_of_le hh hhk
  have hYh : Measurable (firstMark a h X) := measurable_firstMark h𝓕 hX h
  have hXm : Measurable X := measurable_path hX.adapted
  let Good : ℕ → Ω → Prop := fun n ω ↦
    nthLongGapStart ((X ω).timesAt a) h n ≠ ⊤ →
      (X ω).nthLongExcursion a h n ∉ thresholdSet a k
  have hbase : ∀ᵐ ω ∂P, Good 0 ω := by
    have hzero : P {ω | firstMark a h X ω ∈ thresholdSet a k} = 0 := by
      have h := hp0
      rw [Measure.map_apply hYh (measurableSet_thresholdSet a k)] at h
      exact h
    have hnot := measure_eq_zero_iff_ae_notMem.mp hzero
    filter_upwards [hnot] with ω hω
    intro _
    simpa [firstMark] using hω
  have hstep : ∀ n : ℕ, (∀ᵐ ω ∂P, Good n ω) → (∀ᵐ ω ∂P, Good (n + 1) ω) := by
    intro n hgood
    let g : CadlagPath S → CadlagPath S := fun x ↦ x.nthLongExcursion a h 0
    have hg : AEMeasurable g (P.map X) := by
      simpa [g] using
        (GapObservations.aemeasurable_nth (P := P.map X) (X := id) aemeasurable_id h 0).2.2
    have hmapg : (P.map X).map g = P.map (firstMark a h X) := by
      have hcomp := AEMeasurable.map_map_of_aemeasurable (μ := P) hg hXm.aemeasurable
      change (P.map X).map (fun x ↦ x.nthLongExcursion a h 0) =
        P.map (fun ω ↦ (X ω).nthLongExcursion a h 0)
      simpa [Function.comp_def] using hcomp
    have hBad_zero : (P.map X) (g ⁻¹' thresholdSet a k) = 0 := by
      have happ := Measure.map_apply_of_aemeasurable hg (measurableSet_thresholdSet a k)
      rw [← happ, hmapg, hp0]
    have hBad_null : NullMeasurableSet (g ⁻¹' thresholdSet a k) (P.map X) :=
      NullMeasurableSet.of_null hBad_zero
    let τ : Ω → WithTop ℝ≥0 := fun ω ↦ LastReturn.endTime a h n (X ω)
    let hτ : IsStoppingTime 𝓕 τ := LastReturn.stopping_end (a := a) (h := h) h𝓕 hX.adapted n
    have hτmeas : Measurable τ := hτ.measurable'
    let E : Set Ω := {ω | τ ω ≠ ⊤}
    have hEamb : MeasurableSet[hτ.ambientSpace] E := by
      have hτamb : Measurable[hτ.ambientSpace] τ := Kallenberg.measurable_ambientSpace hτ
      exact (measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hτamb |>.compl
    have hv : ∀ᵐ ω ∂P, ω ∈ E → τ ω ≠ ⊤ ∧ (X ω).1 ((τ ω).untopD 0) = a := by
      filter_upwards with ω hω
      exact ⟨hω, endTime_untopD_eq_of_ne_top (a := a) (x := X ω) (h := h) (n := n) hω⟩
    have hshift := map_shift_restrict h𝓕 hX h0 hτ hEamb hv
    let F : Ω → CadlagPath S := fun ω ↦ (X ω).shift ((τ ω).untopD 0)
    have hFmeas : Measurable F := measurable_shift_at hX hτmeas
    have hBad_shift : NullMeasurableSet (g ⁻¹' thresholdSet a k) ((P.restrict E).map F) := by
      change NullMeasurableSet (g ⁻¹' thresholdSet a k)
        ((P.restrict E).map (fun ω ↦ (X ω).shift ((τ ω).untopD 0)))
      rw [hshift]
      exact hBad_null.smul_measure (P E)
    have happly := Measure.map_apply₀ (μ := P.restrict E) hFmeas.aemeasurable hBad_shift
    have hmapzero : (P.restrict E).map F (g ⁻¹' thresholdSet a k) = 0 := by
      change ((P.restrict E).map (fun ω ↦ (X ω).shift ((τ ω).untopD 0))) _ = 0
      rw [hshift, Measure.smul_apply, smul_eq_mul, hBad_zero, mul_zero]
    have hprezero : (P.restrict E) (F ⁻¹' (g ⁻¹' thresholdSet a k)) = 0 := by
      rw [← happly]
      exact hmapzero
    have hinterzero : P (E ∩ F ⁻¹' (g ⁻¹' thresholdSet a k)) = 0 := by
      have := hprezero
      rw [Measure.restrict_apply₀' hEamb.1.nullMeasurableSet] at this
      rwa [Set.inter_comm] at this
    have hnotbad : ∀ᵐ ω ∂P, ¬ (ω ∈ E ∧ F ω ∈ g ⁻¹' thresholdSet a k) :=
      measure_eq_zero_iff_ae_notMem.mp hinterzero
    filter_upwards [hgood, hnotbad] with ω hgoodω hnotω
    intro hn1
    let C : Set ℝ≥0 := (X ω).timesAt a
    have hcard1 : ((n + 1 : ℕ) : ℕ∞) < (longGapStarts C h).encard := by
      simpa [C] using (GapRanks.nth_ne_top_iff_of_pos hh).mp hn1
    have hcard0 : (n : ℕ∞) < (longGapStarts C h).encard :=
      lt_trans (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)) hcard1
    have hn : nthLongGapStart C h n ≠ ⊤ :=
      (GapRanks.nth_ne_top_iff_of_pos hh).mpr hcard0
    have hnotY : (X ω).nthLongExcursion a h n ∉ thresholdSet a k := hgoodω hn
    let s : ℝ≥0 := (nthLongGapStart C h n).toNNReal
    have hsc : (s : ℝ≥0∞) = nthLongGapStart C h n := ENNReal.coe_toNNReal hn
    have hsA : s ∈ longGapStarts C h ∧ (longGapStarts C h ∩ Set.Iio s).encard = n := by
      simpa [C] using GapRanks.nth_eq_coe_iff.mp hsc.symm
    have hYeq : (X ω).nthLongExcursion a h n = (X ω).excursionFrom a s := by
      rw [CadlagPath.nthLongExcursion, ← hsc, ENNReal.toNNReal_coe]
    have hexc := excursionFrom_mem_excursionPaths hsA.1.1
    have hlife_le : lifetime a ((X ω).excursionFrom a s) ≤ (k : ℝ≥0∞) := by
      have hnot' : ¬ ((k : ℝ≥0∞) < lifetime a ((X ω).excursionFrom a s)) := by
        intro hlt
        exact hnotY (by rw [hYeq]; exact hlt)
      exact le_of_not_gt hnot'
    have hlen_le : ((X ω).excursionFrom a s).excursionLength a ≤ (k : ℝ≥0∞) := by
      rwa [lifetime_eq_excursionLength hexc.1] at hlife_le
    have hgap_ne : gapEnd C s ≠ ⊤ := by
      have hsum : (s : ℝ≥0∞) + ((X ω).excursionFrom a s).excursionLength a = gapEnd C s := by
        simpa [C] using hexc.2
      rw [← hsum]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.coe_ne_top, ne_top_of_le_ne_top ENNReal.coe_ne_top hlen_le⟩
    have hτne : τ ω ≠ ⊤ := by
      by_contra htop
      have hiff := endTime_eq_top_iff (a := a) (x := X ω) (h := h) (n := n)
      have hcases := hiff.mp (by simpa [τ] using htop)
      rcases hcases with h | h
      · exact hn (by simpa [C] using h)
      · exact hgap_ne (by simpa [C, s] using h)
    have huC : (X ω).1 ((τ ω).untopD 0) = a := by
      simpa using endTime_untopD_eq_of_ne_top (a := a) (x := X ω) (h := h) (n := n) hτne
    have hu_to : (τ ω).untopD 0 =
        (gapEnd C (nthLongGapStart C h n).toNNReal).toNNReal := by
      simpa [C, τ] using
        (untopD_endTime_eq_toNNReal (a := a) (x := X ω) (h := h) (n := n) hτne)
    have hu : (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) =
        gapEnd C (nthLongGapStart C h n).toNNReal := by
      rw [hu_to, ENNReal.coe_toNNReal hgap_ne]
    have hsucc : (X ω).nthLongExcursion a h (n + 1) =
        ((X ω).shift ((τ ω).untopD 0)).nthLongExcursion a h 0 :=
      nthLongExcursion_succ_eq_shift (a := a) (x := X ω) (h := h) (u := (τ ω).untopD 0) (n := n)
        hh huC hu hn hn1
    have hnotbadω : F ω ∉ g ⁻¹' thresholdSet a k := by
      intro hmem
      exact hnotω ⟨hτne, hmem⟩
    have hnotg : g (F ω) ∉ thresholdSet a k := hnotbadω
    change (X ω).nthLongExcursion a h (n + 1) ∉ thresholdSet a k
    rw [hsucc]
    exact hnotg
  have hAllGood : ∀ n : ℕ, ∀ᵐ ω ∂P, Good n ω := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih => exact hstep n ih
  have hAll : ∀ᵐ ω ∂P, ∀ n : ℕ, Good n ω := ae_all_iff.mpr hAllGood
  have hnotzero_k : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a k = 0 := by
    intro hz
    exact not_lt_of_ge ((zero_count_iff_le (X := X) hkpos).mp hz) hk
  have hposk := LastReturn.ae_pos_count h𝓕 hX h0 hnotzero_k
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hAll, hposk] with ω hgoodω hposkω
    let C : Set ℝ≥0 := (X ω).timesAt a
    let Ah : Set ℝ≥0 := longGapStarts C h
    let Ak : Set ℝ≥0 := longGapStarts C k
    have hcardk : (0 : ℕ∞) < Ak.encard := by
      rw [← longExcursionCount_eq_encard (X ω) k]
      exact hposkω
    have hsk_ne : nthLongGapStart C k 0 ≠ ⊤ :=
      (GapRanks.nth_ne_top_iff_of_pos hkpos).mpr hcardk
    let sk : ℝ≥0 := (nthLongGapStart C k 0).toNNReal
    have hskc : (sk : ℝ≥0∞) = nthLongGapStart C k 0 := ENNReal.coe_toNNReal hsk_ne
    have hskA : sk ∈ Ak ∧ (Ak ∩ Set.Iio sk).encard = 0 := by
      simpa [Ak] using GapRanks.nth_eq_coe_iff.mp hskc.symm
    have hskAh : sk ∈ Ah := by
      refine ⟨hskA.1.1, ?_⟩
      exact lt_of_le_of_lt (by
        simpa [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr (add_le_add_left hhk sk)) hskA.1.2
    have hfin : (Ah ∩ Set.Iio sk).Finite :=
      (GapRanks.finite_longGapStarts_Iic hh sk).subset (fun y hy => ⟨hy.1, le_of_lt hy.2⟩)
    obtain ⟨N, hN⟩ := hfin.exists_encard_eq_coe
    have hN' : (Ah ∩ Set.Iio sk).encard = (N : ℕ∞) := hN
    have hnthN : nthLongGapStart C h N = (sk : ℝ≥0∞) := by
      apply GapRanks.nth_eq_coe_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa [Ah] using hskAh
      · simpa [Ah] using hN'
    have hNne : nthLongGapStart C h N ≠ ⊤ := by
      rw [hnthN]
      exact ENNReal.coe_ne_top
    have hnotYN : (X ω).nthLongExcursion a h N ∉ thresholdSet a k := hgoodω N hNne
    have hYN : (X ω).nthLongExcursion a h N = (X ω).excursionFrom a sk := by
      rw [CadlagPath.nthLongExcursion, hnthN, ENNReal.toNNReal_coe]
    have hexc := excursionFrom_mem_excursionPaths hskA.1.1
    have hlen : (k : ℝ≥0∞) < ((X ω).excursionFrom a sk).excursionLength a := by
      have hsum : (sk : ℝ≥0∞) + ((X ω).excursionFrom a sk).excursionLength a =
          gapEnd C sk := by simpa [C] using hexc.2
      have hlt : (sk : ℝ≥0∞) + (k : ℝ≥0∞) <
          (sk : ℝ≥0∞) + ((X ω).excursionFrom a sk).excursionLength a := by
        rw [hsum]
        exact hskA.1.2
      exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp hlt
    have hmem : (X ω).nthLongExcursion a h N ∈ thresholdSet a k := by
      rw [hYN]
      have hlife : (k : ℝ≥0∞) < lifetime a ((X ω).excursionFrom a sk) := by
        rwa [lifetime_eq_excursionLength hexc.1]
      exact hlife
    exact hnotYN hmem
  have h0 : P (Set.univ : Set Ω) = 0 := by
    have h := ae_iff.mp hfalse
    rwa [show {ω : Ω | ¬ False} = Set.univ by ext; simp] at h
  have h1 : P (Set.univ : Set Ω) = 1 := measure_univ
  rw [h0] at h1
  exact zero_ne_one h1

private lemma ae_nthLongGapStart_ne_top [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    {h : ℝ≥0} (hh : 0 < h) (hlt : (h : ℝ≥0∞) < criticalExcursionLength a X P) :
    ∀ᵐ ω ∂P, nthLongGapStart ((X ω).timesAt a) h 0 ≠ ⊤ := by
  have hnotzero : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0 := by
    intro hz
    exact not_lt_of_ge ((zero_count_iff_le (X := X) hh).mp hz) hlt
  have hpos := LastReturn.ae_pos_count h𝓕 hX h0 hnotzero
  filter_upwards [hpos] with ω hω
  have hcard : (0 : ℕ∞) < (longGapStarts ((X ω).timesAt a) h).encard := by
    rw [← longExcursionCount_eq_encard]
    exact hω
  exact (GapRanks.nth_ne_top_iff_of_pos hh).mpr hcard

private lemma restrict_inter_eq_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (h : μ tᶜ = 0) :
    μ.restrict (s ∩ t) = μ.restrict s := by
  apply Measure.ext
  intro B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  simpa [Set.inter_assoc] using measure_inter_conull (s := B ∩ s) h

private lemma consistency [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    {h k : ℝ≥0} (hh : 0 < h) (hhk : h ≤ k)
    (hk : (k : ℝ≥0∞) < criticalExcursionLength a X P) :
    P.map (firstMark a k X) = cond (P.map (firstMark a h X)) (thresholdSet a k) := by
  have hkpos : 0 < k := lt_of_lt_of_le hh hhk
  have hlt_h : (h : ℝ≥0∞) < criticalExcursionLength a X P :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hhk) hk
  let μh : Measure (CadlagPath S) := P.map (firstMark a h X)
  let μk : Measure (CadlagPath S) := P.map (firstMark a k X)
  let E : Set (CadlagPath S) := thresholdSet a k
  have hEmeas : MeasurableSet E := measurableSet_thresholdSet a k
  let p : ℝ≥0∞ := μh E
  have hp0 : p ≠ 0 :=
    measure_thresholdSet_firstMark_ne_zero h𝓕 hX h0 hh hhk hk
  have hpne_top : p ≠ ⊤ := measure_ne_top μh E
  have hYh : Measurable (firstMark a h X) := measurable_firstMark h𝓕 hX h
  have hYk : Measurable (firstMark a k X) := measurable_firstMark h𝓕 hX k
  have hXm : Measurable X := measurable_path hX.adapted
  have hPA : P {ω | firstMark a h X ω ∈ E} = p := by
    change P (firstMark a h X ⁻¹' E) = (P.map (firstMark a h X)) E
    exact (Measure.map_apply hYh hEmeas).symm
  have hEqB : ∀ B : Set (CadlagPath S), MeasurableSet B →
      μk B = μh (E ∩ B) + (1 - p) * μk B := by
    intro B hB
    let A : Set Ω := {ω | firstMark a h X ω ∈ E}
    have hAmeas : MeasurableSet A := hEmeas.preimage hYh
    let YkSet : Set Ω := {ω | firstMark a k X ω ∈ B}
    have hYk_eq_Yh_ae : ∀ᵐ ω ∂P, ω ∈ A → firstMark a k X ω = firstMark a h X ω := by
      filter_upwards [ae_nthLongGapStart_ne_top h𝓕 hX h0 hh hlt_h] with ω hn hAω
      have hmem : (X ω).nthLongExcursion a h 0 ∈ thresholdSet a k := by
        simpa [A, firstMark, E] using hAω
      have hdet := nthLongExcursion_zero_eq_of_mem_thresholdSet (a := a) (x := X ω) (h := h) (k := k)
        hhk hn hmem
      simpa [firstMark] using hdet
    have hFirst : P (A ∩ YkSet) = μh (E ∩ B) := by
      have hAE : (A ∩ YkSet) =ᵐ[P] (A ∩ {ω | firstMark a h X ω ∈ B}) := by
        filter_upwards [hYk_eq_Yh_ae] with ω hω
        apply propext
        simp only [Set.mem_inter_iff, YkSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hA, hBω⟩
          exact ⟨hA, by rwa [← hω hA]⟩
        · rintro ⟨hA, hBω⟩
          exact ⟨hA, by rwa [hω hA]⟩
      calc
        P (A ∩ YkSet) = P (A ∩ {ω | firstMark a h X ω ∈ B}) := measure_congr hAE
        _ = P {ω | firstMark a h X ω ∈ E ∩ B} := by
              congr 1
        _ = μh (E ∩ B) := by
              change P (firstMark a h X ⁻¹' (E ∩ B)) = (P.map (firstMark a h X)) (E ∩ B)
              exact (Measure.map_apply hYh (hEmeas.inter hB)).symm
    let τ : Ω → WithTop ℝ≥0 := fun ω ↦ LastReturn.endTime a h 0 (X ω)
    let hτ : IsStoppingTime 𝓕 τ := LastReturn.stopping_end (a := a) (h := h) h𝓕 hX.adapted 0
    let E' : Set Ω := {ω | τ ω ≠ ⊤ ∧ firstMark a h X ω ∉ E}
    have hE'amb : MeasurableSet[hτ.ambientSpace] E' := by
      have h := LastReturn.measurable_completed_pair (a := a) (h := h) h𝓕 hX 0
        (B := Set.univ) MeasurableSet.univ (A := Eᶜ) hEmeas.compl
      convert h using 1
      ext ω
      simp [E', τ, firstMark]
    have hAcompl_ae : Aᶜ =ᵐ[P] E' := by
      filter_upwards [ae_nthLongGapStart_ne_top h𝓕 hX h0 hh hlt_h] with ω hn
      apply propext
      constructor
      · intro hnotin
        refine ⟨?_, hnotin⟩
        exact endTime_ne_top_of_not_mem_thresholdSet (a := a) (x := X ω) (h := h) (k := k) (n := 0)
          hn (by simpa [A, E, firstMark] using hnotin)
      · rintro ⟨_, hnotin⟩
        exact hnotin
    let F : Ω → CadlagPath S := fun ω ↦ (X ω).shift ((τ ω).untopD 0)
    have hv : ∀ᵐ ω ∂P, ω ∈ E' → τ ω ≠ ⊤ ∧ (X ω).1 ((τ ω).untopD 0) = a := by
      filter_upwards with ω hω
      exact ⟨hω.1, endTime_untopD_eq_of_ne_top (a := a) (x := X ω) (h := h) (n := 0) hω.1⟩
    have hshift := map_shift_restrict h𝓕 hX h0 hτ hE'amb hv
    have hτmeas : Measurable τ := hτ.measurable'
    have hFmeas : Measurable F := measurable_shift_at hX hτmeas
    let g : CadlagPath S → CadlagPath S := fun x ↦ x.nthLongExcursion a k 0
    have hg : AEMeasurable g (P.map X) := by
      simpa [g] using
        (GapObservations.aemeasurable_nth (P := P.map X) (X := id) aemeasurable_id k 0).2.2
    have hmapg : (P.map X).map g = μk := by
      have hcomp := AEMeasurable.map_map_of_aemeasurable (μ := P) hg hXm.aemeasurable
      change (P.map X).map (fun x ↦ x.nthLongExcursion a k 0) =
        P.map (fun ω ↦ (X ω).nthLongExcursion a k 0)
      simpa [Function.comp_def] using hcomp
    have hgB : (P.map X) (g ⁻¹' B) = μk B := by
      have happ := Measure.map_apply_of_aemeasurable hg hB
      rw [← happ, hmapg]
    have hD_null : NullMeasurableSet (g ⁻¹' B) (P.map X) := hg.nullMeasurableSet_preimage hB
    have hD_shift : NullMeasurableSet (g ⁻¹' B) ((P.restrict E').map F) := by
      change NullMeasurableSet (g ⁻¹' B)
        ((P.restrict E').map (fun ω ↦ (X ω).shift ((τ ω).untopD 0)))
      rw [hshift]
      exact hD_null.smul_measure (P E')
    have hYk_shift_ae : ∀ᵐ ω ∂P, ω ∈ E' → firstMark a k X ω = g (F ω) := by
      filter_upwards [ae_nthLongGapStart_ne_top h𝓕 hX h0 hh hlt_h,
                      ae_nthLongGapStart_ne_top h𝓕 hX h0 hkpos hk] with ω hnh hnk hE'ω
      let C : Set ℝ≥0 := (X ω).timesAt a
      have hnot : (X ω).nthLongExcursion a h 0 ∉ thresholdSet a k := by
        simpa [E', E, firstMark, τ] using hE'ω.2
      have hgap_ne : gapEnd C (nthLongGapStart C h 0).toNNReal ≠ ⊤ := by
        intro hgne
        have htop : LastReturn.endTime a h 0 (X ω) = ⊤ :=
          (endTime_eq_top_iff (a := a) (x := X ω) (h := h) (n := 0)).mpr
            (Or.inr (by simpa [C] using hgne))
        exact hE'ω.1 (by simpa [τ] using htop)
      have huC : (X ω).1 ((τ ω).untopD 0) = a :=
        endTime_untopD_eq_of_ne_top (a := a) (x := X ω) (h := h) (n := 0) hE'ω.1
      have hu_to : (τ ω).untopD 0 =
          (gapEnd C (nthLongGapStart C h 0).toNNReal).toNNReal := by
        simpa [C, τ] using
          (untopD_endTime_eq_toNNReal (a := a) (x := X ω) (h := h) (n := 0) hE'ω.1)
      have hu : (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) =
          gapEnd C (nthLongGapStart C h 0).toNNReal := by
        rw [hu_to, ENNReal.coe_toNNReal hgap_ne]
      have hdet := nthLongExcursion_zero_eq_shift_of_not_mem_thresholdSet (a := a) (x := X ω)
        (h := h) (k := k) (u := (τ ω).untopD 0) hhk hnh hnk hu huC hnot
      simpa [firstMark, g, F, τ, C] using hdet
    have hSecond_set : (Aᶜ ∩ YkSet) =ᵐ[P] (E' ∩ F ⁻¹' (g ⁻¹' B)) := by
      filter_upwards [hYk_shift_ae, hAcompl_ae] with ω hshiftω hAiff
      apply propext
      constructor
      · rintro ⟨hAc, hBω⟩
        have hE'ω : ω ∈ E' := hAiff.mp hAc
        refine ⟨hE'ω, ?_⟩
        have h1 : firstMark a k X ω = g (F ω) := hshiftω hE'ω
        have hBω' : firstMark a k X ω ∈ B := by simpa [YkSet] using hBω
        change g (F ω) ∈ B
        rwa [← h1]
      · rintro ⟨hE'ω, hBω⟩
        refine ⟨hAiff.mpr hE'ω, ?_⟩
        have h1 : firstMark a k X ω = g (F ω) := hshiftω hE'ω
        change g (F ω) ∈ B at hBω
        have hBω' : firstMark a k X ω ∈ B := by rwa [h1]
        simpa [YkSet] using hBω'
    have hSecond : P (Aᶜ ∩ YkSet) = (1 - p) * μk B := by
      have hPE' : P E' = 1 - p := by
        have hPc : P Aᶜ = 1 - p := by
          rw [measure_compl hAmeas (measure_ne_top P A), measure_univ, hPA]
        rw [← hPc]
        exact measure_congr hAcompl_ae.symm
      have h1 : P (Aᶜ ∩ YkSet) = P (E' ∩ F ⁻¹' (g ⁻¹' B)) := measure_congr hSecond_set
      have h2 : P (E' ∩ F ⁻¹' (g ⁻¹' B)) = (P.restrict E') (F ⁻¹' (g ⁻¹' B)) := by
        rw [Measure.restrict_apply₀' hE'amb.1.nullMeasurableSet, Set.inter_comm]
      have h3 : ((P.restrict E').map F) (g ⁻¹' B) =
          (P.restrict E') (F ⁻¹' (g ⁻¹' B)) :=
        Measure.map_apply₀ hFmeas.aemeasurable hD_shift
      have h4 : ((P.restrict E').map F) (g ⁻¹' B) = (P E' • P.map X) (g ⁻¹' B) := by
        rw [hshift]
      have h5 : (P E' • P.map X) (g ⁻¹' B) = P E' * μk B := by
        rw [Measure.smul_apply, smul_eq_mul, hgB]
      calc
        P (Aᶜ ∩ YkSet) = P (E' ∩ F ⁻¹' (g ⁻¹' B)) := h1
        _ = (P.restrict E') (F ⁻¹' (g ⁻¹' B)) := h2
        _ = ((P.restrict E').map F) (g ⁻¹' B) := h3.symm
        _ = (P E' • P.map X) (g ⁻¹' B) := h4
        _ = P E' * μk B := h5
        _ = (1 - p) * μk B := by rw [hPE']
    have hsplit : P YkSet = P (A ∩ YkSet) + P (Aᶜ ∩ YkSet) := by
      have h := measure_inter_add_sdiff (μ := P) YkSet hAmeas
      have hset : YkSet \ A = Aᶜ ∩ YkSet := by
        ext ω
        simp [Set.mem_sdiff, and_comm]
      rw [Set.inter_comm YkSet A, hset] at h
      exact h.symm
    calc
      μk B = P YkSet := by
        change (P.map (firstMark a k X)) B = P {ω | firstMark a k X ω ∈ B}
        exact Measure.map_apply hYk hB
      _ = P (A ∩ YkSet) + P (Aᶜ ∩ YkSet) := hsplit
      _ = μh (E ∩ B) + (1 - p) * μk B := by rw [hFirst, hSecond]
  have hp_le_one : p ≤ 1 := by
    have hle : p ≤ μh Set.univ := measure_mono (Set.subset_univ E)
    rw [measure_univ] at hle
    exact hle
  have hmulB : ∀ B : Set (CadlagPath S), MeasurableSet B →
      p * μk B = μh (E ∩ B) := by
    intro B hB
    have hEq := hEqB B hB
    have hx_fin : μk B ≠ ⊤ := measure_ne_top μk B
    have hx_le_one : μk B ≤ 1 := by
      have hle : μk B ≤ μk Set.univ := measure_mono (Set.subset_univ B)
      rw [measure_univ] at hle
      exact hle
    have ha_fin : μh (E ∩ B) ≠ ⊤ := measure_ne_top μh _
    have hsub_ne_top : (1 - p) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have h1p : (1 - p).toReal = 1 - p.toReal := by
      rw [ENNReal.toReal_sub_of_le hp_le_one (by simp)]
      simp
    have hprod_fin : (1 - p) * μk B ≠ ⊤ := ENNReal.mul_ne_top hsub_ne_top hx_fin
    have h := congrArg ENNReal.toReal hEq
    rw [ENNReal.toReal_add ha_fin hprod_fin, ENNReal.toReal_mul, h1p] at h
    have hlin : p.toReal * (μk B).toReal = (μh (E ∩ B)).toReal := by
      linarith
    have hpμ_fin : p * μk B ≠ ⊤ := ENNReal.mul_ne_top hpne_top hx_fin
    exact (ENNReal.toReal_eq_toReal_iff' hpμ_fin ha_fin).mp (by
      rw [ENNReal.toReal_mul]
      exact hlin)
  apply Measure.ext
  intro B hB
  rw [cond_apply hEmeas μh B]
  have hmul := hmulB B hB
  rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel hp0 hpne_top, one_mul]

private lemma exists_excursionLaw_of_critical_pos [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hcritpos : 0 < criticalExcursionLength a X P) :
    ∃ ν : Measure (CadlagPath S), IsExcursionLaw a X ν P ∧ SigmaFinite ν := by
  obtain ⟨r, hr0, hrlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hcritpos
  let k : ℝ≥0 := r
  have hk0 : 0 < k := ENNReal.coe_pos.mp hr0
  have hklt : (k : ℝ≥0∞) < criticalExcursionLength a X P := hrlt
  let b : ℕ → ℝ≥0 := fun n ↦ seqStep k n
  let F : Set (CadlagPath S) := thresholdSet a k
  let μ : ℕ → Measure (CadlagPath S) := fun n ↦ P.map (firstMark a (b n) X)
  let c : ℕ → ℝ≥0∞ := fun n ↦ μ n F
  let M : ℕ → Measure (CadlagPath S) := fun n ↦ (c n)⁻¹ • μ n
  let En : ℕ → Set (CadlagPath S) := fun n ↦ thresholdSet a (b n)
  let d : ℕ → Set (CadlagPath S) := fun n ↦ disjointed En n
  let ν : Measure (CadlagPath S) := Measure.sum fun n ↦ (M n).restrict (d n)
  have hb0 : ∀ n, 0 < b n := fun n ↦ seqStep_pos hk0 n
  have hbklt : ∀ n, (b n : ℝ≥0∞) < criticalExcursionLength a X P :=
    fun n ↦ seqStep_lt_critical hklt n
  have hble : ∀ n, b n ≤ k := fun n ↦ seqStep_le_self k n
  have hFmeas : MeasurableSet F := measurableSet_thresholdSet a k
  have hEnmeas : ∀ n, MeasurableSet (En n) := fun n ↦ measurableSet_thresholdSet a (b n)
  have hdmeas : ∀ n, MeasurableSet (d n) := fun n ↦ MeasurableSet.disjointed hEnmeas n
  have hdsub : ∀ n, d n ⊆ En n := fun n ↦ disjointed_subset En n
  have hddisj : Pairwise (Function.onFun Disjoint d) := by
    simpa [d] using disjoint_disjointed En
  have hEnmono : Monotone En := by
    intro i j hij u hu
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (seqStep_antitone k hij)) hu
  have hc0 : ∀ n, c n ≠ 0 := fun n ↦
    measure_thresholdSet_firstMark_ne_zero h𝓕 hX h0 (hb0 n) (hble n) hklt
  have hctop : ∀ n, c n ≠ ⊤ := fun n ↦ measure_ne_top (μ n) F
  have hcons : ∀ i j, i ≤ j → μ i = cond (μ j) (En i) := by
    intro i j hij
    exact consistency h𝓕 hX h0 (hb0 j) (seqStep_antitone k hij) (hbklt i)
  have hM_restrict : ∀ i j, i ≤ j → (M j).restrict (En i) = M i := by
    intro i j hij
    let dd : ℝ≥0∞ := μ j (En i)
    have hdd0 : dd ≠ 0 :=
      measure_thresholdSet_firstMark_ne_zero h𝓕 hX h0 (hb0 j) (seqStep_antitone k hij) (hbklt i)
    have hddtop : dd ≠ ⊤ := measure_ne_top (μ j) (En i)
    have hFsub : F ⊆ En i := by
      intro u hu
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hble i)) hu
    have hci : c i = dd⁻¹ * c j := by
      have h := congrArg (fun ν : Measure (CadlagPath S) => ν F) (hcons i j hij)
      rw [cond_apply (hEnmeas i) (μ j) F, Set.inter_eq_self_of_subset_right hFsub] at h
      simpa [c, dd, F] using h
    have hμr : (μ j).restrict (En i) = dd • μ i := by
      have hcond : μ i = dd⁻¹ • (μ j).restrict (En i) := by
        have h := hcons i j hij
        rw [ProbabilityTheory.cond] at h
        simpa [dd, En] using h
      calc
        (μ j).restrict (En i) = dd • (dd⁻¹ • (μ j).restrict (En i)) := by
          rw [smul_smul, ENNReal.mul_inv_cancel hdd0 hddtop, one_smul]
        _ = dd • μ i := by rw [← hcond]
    have hinv : (c i)⁻¹ = (c j)⁻¹ * dd := by
      rw [hci]
      have h1 : (dd⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr hddtop
      have h2 : (dd⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr hdd0
      rw [ENNReal.mul_inv (Or.inl h1) (Or.inl h2), inv_inv, mul_comm]
    change ((c j)⁻¹ • μ j).restrict (En i) = (c i)⁻¹ • μ i
    rw [Measure.restrict_smul, hμr, smul_smul, hinv]
  have hd_disj_En : ∀ {n j : ℕ}, j < n → Disjoint (d n) (En j) := by
    intro n j hjn
    rw [Set.disjoint_left]
    intro x hx hxj
    have hx' : x ∈ disjointed En n := by simpa [d] using hx
    rw [disjointed_eq_inter_compl En n] at hx'
    have hcompl : x ∈ (En j)ᶜ := Set.mem_iInter₂.mp hx'.2 j hjn
    exact hcompl hxj
  have hν_restrict_b : ∀ j, ν.restrict (En j) = M j := by
    intro j
    have hterm : ∀ n, ((M n).restrict (d n)).restrict (En j) = (M j).restrict (d n) := by
      intro n
      rcases le_total n j with hnj | hjn
      · have hsub : d n ⊆ En j := (hdsub n).trans (hEnmono hnj)
        rw [Measure.restrict_restrict (hEnmeas j), Set.inter_eq_self_of_subset_right hsub]
        rw [← hM_restrict n j hnj]
        exact Measure.restrict_restrict_of_subset (hdsub n)
      · rcases lt_or_eq_of_le hjn with hjnlt | rfl
        · have hdisj := hd_disj_En hjnlt
          have hempty : En j ∩ d n = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro x hx
            exact Set.disjoint_left.mp hdisj hx.2 hx.1
          have hterm0 : ((M n).restrict (d n)).restrict (En j) = 0 := by
            rw [Measure.restrict_restrict (hEnmeas j), hempty, Measure.restrict_empty]
          have hempty' : d n ∩ En j = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro x hx
            exact Set.disjoint_left.mp hdisj hx.1 hx.2
          have hright0 : (M j).restrict (d n) = 0 := by
            have h := hM_restrict j j le_rfl
            rw [← h, Measure.restrict_restrict (hdmeas n), hempty', Measure.restrict_empty]
          rw [hterm0, hright0]
        · rw [Measure.restrict_restrict (hEnmeas j), Set.inter_eq_self_of_subset_right (hdsub j)]
    have hsumr : ν.restrict (En j) =
        Measure.sum fun n ↦ ((M n).restrict (d n)).restrict (En j) := by
      dsimp [ν]
      exact Measure.restrict_sum _ (hEnmeas j)
    rw [hsumr]
    simp_rw [hterm]
    have hMsub : En j ⊆ ⋃ n, d n := by
      rw [show (⋃ n, d n) = ⋃ n, En n from iUnion_disjointed]
      exact Set.subset_iUnion En j
    have hMsupp : (M j).restrict (⋃ n, d n) = M j := by
      apply le_antisymm Measure.restrict_le_self
      calc
        M j = (M j).restrict (En j) := (hM_restrict j j le_rfl).symm
        _ ≤ (M j).restrict (⋃ n, d n) := Measure.restrict_mono_set (M j) hMsub
    rw [← Measure.restrict_iUnion hddisj hdmeas, hMsupp]
  have hν_restrict_h : ∀ {h : ℝ≥0}, 0 < h →
      (h : ℝ≥0∞) < criticalExcursionLength a X P →
      ∃ α : ℝ≥0∞, α ≠ 0 ∧ α ≠ ⊤ ∧
        ν.restrict (thresholdSet a h) = α • P.map (firstMark a h X) := by
    intro h hh hlt
    obtain ⟨j, hjle⟩ := exists_seqStep_le hk0 hh
    let dd : ℝ≥0∞ := μ j (thresholdSet a h)
    have hdd0 : dd ≠ 0 :=
      measure_thresholdSet_firstMark_ne_zero h𝓕 hX h0 (hb0 j) hjle hlt
    have hddtop : dd ≠ ⊤ := measure_ne_top (μ j) (thresholdSet a h)
    have hcons_h : P.map (firstMark a h X) = cond (μ j) (thresholdSet a h) :=
      consistency h𝓕 hX h0 (hb0 j) hjle hlt
    have hμr : (μ j).restrict (thresholdSet a h) = dd • P.map (firstMark a h X) := by
      have hcond : P.map (firstMark a h X) = dd⁻¹ • (μ j).restrict (thresholdSet a h) := by
        have h := hcons_h
        rw [ProbabilityTheory.cond] at h
        simpa [dd] using h
      calc
        (μ j).restrict (thresholdSet a h) =
            dd • (dd⁻¹ • (μ j).restrict (thresholdSet a h)) := by
          rw [smul_smul, ENNReal.mul_inv_cancel hdd0 hddtop, one_smul]
        _ = dd • P.map (firstMark a h X) := by rw [← hcond]
    have hEsub : thresholdSet a h ⊆ En j := by
      intro u hu
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hjle) hu
    have hνr : ν.restrict (thresholdSet a h) =
        (c j)⁻¹ • ((μ j).restrict (thresholdSet a h)) := by
      rw [← Measure.restrict_restrict_of_subset hEsub, hν_restrict_b j]
      change ((c j)⁻¹ • μ j).restrict (thresholdSet a h) = _
      rw [Measure.restrict_smul]
    have hνr' : ν.restrict (thresholdSet a h) =
        ((c j)⁻¹ * dd) • P.map (firstMark a h X) := by
      rw [hνr, hμr, smul_smul]
    let α : ℝ≥0∞ := (c j)⁻¹ * dd
    have hα0 : α ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.mpr (hctop j)) hdd0
    have hαtop : α ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hc0 j)) hddtop
    exact ⟨α, hα0, hαtop, hνr'⟩
  have hMDc : ∀ n, (M n) (longExcursions a (b n))ᶜ = 0 := by
    intro n
    let Dn : Set (CadlagPath S) := longExcursions a (b n)
    have hDnull : NullMeasurableSet Dn (μ n) := nullMeasurableSet_longExcursions (b n) (μ n)
    have hμD : (μ n) Dn = 1 :=
      measure_longExcursions_firstMark_eq_one h𝓕 hX h0 (hb0 n) (hbklt n)
    have hμDc : (μ n) Dnᶜ = 0 := by
      have hequniv : Dn =ᵐ[μ n] Set.univ :=
        (ae_eq_univ_iff_measure_eq hDnull).mpr (by rw [hμD, measure_univ])
      exact ae_eq_univ.mp hequniv
    change (((c n)⁻¹ • μ n) Dnᶜ) = 0
    rw [Measure.smul_apply, smul_eq_mul, hμDc, mul_zero]
  have hν_compl : ν (excursionPaths a)ᶜ = 0 := by
    dsimp [ν]
    rw [Measure.sum_apply_of_countable]
    rw [ENNReal.tsum_eq_zero]
    intro n
    have hterm : ((M n).restrict (d n)) (excursionPaths a)ᶜ =
        (M n) ((excursionPaths a)ᶜ ∩ d n) := by
      rw [Measure.restrict_apply' (hdmeas n)]
    rw [hterm]
    have hsub : (excursionPaths a)ᶜ ∩ d n ⊆ (longExcursions a (b n))ᶜ := by
      intro u hu hlong
      exact hu.1 hlong.1
    exact measure_mono_null hsub (hMDc n)
  have hν_zero : ∀ {h : ℝ≥0}, 0 < h → criticalExcursionLength a X P ≤ (h : ℝ≥0∞) →
      ν (longExcursions a h) = 0 := by
    intro h hh hcrit
    have hνEh : ν (thresholdSet a h) = 0 := by
      dsimp [ν]
      rw [Measure.sum_apply _ (measurableSet_thresholdSet a h)]
      rw [ENNReal.tsum_eq_zero]
      intro n
      have hterm : ((M n).restrict (d n)) (thresholdSet a h) =
          (M n) (thresholdSet a h ∩ d n) := by
        rw [Measure.restrict_apply' (hdmeas n)]
      rw [hterm]
      have hμzero : (μ n) (thresholdSet a h) = 0 :=
        measure_thresholdSet_firstMark_eq_zero_of_le_critical h𝓕 hX h0 (hb0 n) (hbklt n) hh hcrit
      have hMzero : (M n) (thresholdSet a h) = 0 := by
        change (((c n)⁻¹ • μ n) (thresholdSet a h)) = 0
        rw [Measure.smul_apply, smul_eq_mul, hμzero, mul_zero]
      exact measure_mono_null Set.inter_subset_left hMzero
    rw [longExcursions_eq_thresholdSet_inter_excursionPaths]
    exact measure_mono_null Set.inter_subset_left hνEh
  have hνlaw : IsExcursionLaw a X ν P := by
    refine ⟨hν_compl, ?_, ?_, ?_, ?_⟩
    · intro h hh hlt
      obtain ⟨α, hα0, hαtop, hνr⟩ := hν_restrict_h hh hlt
      have hνE : ν (thresholdSet a h) = α := by
        rw [← Measure.restrict_apply_univ (μ := ν) (thresholdSet a h), hνr,
          Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [longExcursions_eq_thresholdSet_inter_excursionPaths,
        measure_inter_conull hν_compl, hνE]
      exact hα0
    · intro h hh hlt
      obtain ⟨α, hα0, hαtop, hνr⟩ := hν_restrict_h hh hlt
      have hνE : ν (thresholdSet a h) = α := by
        rw [← Measure.restrict_apply_univ (μ := ν) (thresholdSet a h), hνr,
          Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [longExcursions_eq_thresholdSet_inter_excursionPaths,
        measure_inter_conull hν_compl, hνE]
      exact hαtop
    · intro h hh hlt
      obtain ⟨α, hα0, hαtop, hνr⟩ := hν_restrict_h hh hlt
      have hνE : ν (thresholdSet a h) = α := by
        rw [← Measure.restrict_apply_univ (μ := ν) (thresholdSet a h), hνr,
          Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      have hνD : ν (longExcursions a h) = α := by
        rw [longExcursions_eq_thresholdSet_inter_excursionPaths,
          measure_inter_conull hν_compl, hνE]
      have hrestrictD : ν.restrict (longExcursions a h) =
          ν.restrict (thresholdSet a h) := by
        rw [longExcursions_eq_thresholdSet_inter_excursionPaths]
        exact restrict_inter_eq_of_compl_eq_zero hν_compl
      have hcond : cond ν (longExcursions a h) = P.map (firstMark a h X) := by
        rw [ProbabilityTheory.cond, hνD, hrestrictD, hνr, smul_smul,
          ENNReal.inv_mul_cancel hα0 hαtop, one_smul]
      rw [hcond]
      change HasLaw (firstMark a h X) (P.map (firstMark a h X)) P
      exact hasLaw_map (measurable_firstMark h𝓕 hX h).aemeasurable
    · intro h hh hle
      exact hν_zero hh hle
  exact ⟨ν, hνlaw, isExcursionLaw_sigmaFinite hνlaw⟩

/-- [kallenberg2021], Lemma 29.10 (i): a process that starts at `a` and is regenerative at `a` has
an excursion law `ν` at `a`, and `ν` is σ-finite. It is not needed that the closure of `Ξ` is almost
surely perfect. If `a` is absorbing, then `ν = 0`. -/
theorem exists_isExcursionLaw [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) :
    ∃ ν : Measure (CadlagPath S), IsExcursionLaw a X ν P ∧ SigmaFinite ν := by
  by_cases hcrit0 : criticalExcursionLength a X P = 0
  · refine ⟨0, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro h hh hlt
        rw [hcrit0] at hlt
        exact absurd hlt (not_lt_of_ge bot_le)
      · intro h hh hlt
        rw [hcrit0] at hlt
        exact absurd hlt (not_lt_of_ge bot_le)
      · intro h hh hlt
        rw [hcrit0] at hlt
        exact absurd hlt (not_lt_of_ge bot_le)
      · intro h hh hle
        simp
    · infer_instance
  · have hcritpos : 0 < criticalExcursionLength a X P :=
      lt_of_le_of_ne bot_le (Ne.symm hcrit0)
    exact exists_excursionLaw_of_critical_pos h𝓕 hX h0 hcritpos

end ThresholdLaws

end Kallenberg.Internal.LocalTime
