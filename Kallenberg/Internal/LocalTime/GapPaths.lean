/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.LocalTime.RegenerativeSets
import Kallenberg.Internal.ErgodicTheory.CadlagPathShift

/-! # Auxiliary results: Absorption, lengths and shifts

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- Shifting a path adds the shift to the right ends of the gaps of its visits to `a`. -/
private lemma gapEnd_shift {S : Type*} [TopologicalSpace S] (x : CadlagPath S) (a : S) (s : ℝ≥0) :
    gapEnd (x.timesAt a) s = gapEnd ((x.shift s).timesAt a) 0 + (s : ℝ≥0∞) := by
  let R : Set ℝ≥0 := {r | 0 < r ∧ r ∈ (x.shift s).timesAt a}
  let T : Set ℝ≥0 := {t | s < t ∧ t ∈ x.timesAt a}
  have hset : ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' T) =
      (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) + (s : ℝ≥0∞)) '' R := by
    ext y
    constructor
    · rintro ⟨t, ⟨hst, htC⟩, rfl⟩
      refine ⟨t - s, ⟨tsub_pos_of_lt hst, ?_⟩, ?_⟩
      · change x.1 ((t - s) + s) = a
        rw [tsub_add_cancel_of_le (le_of_lt hst)]
        exact htC
      · change ((t - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = (t : ℝ≥0∞)
        rw [← ENNReal.coe_add, tsub_add_cancel_of_le (le_of_lt hst)]
    · rintro ⟨r, ⟨hr0, hrC⟩, rfl⟩
      refine ⟨r + s, ⟨?_, ?_⟩, ENNReal.coe_add r s⟩
      · simpa [add_comm] using add_lt_add_left hr0 s
      · change x.1 (r + s) = a
        exact hrC
  unfold gapEnd
  rw [hset]
  calc
    sInf ((fun r : ℝ≥0 ↦ (r : ℝ≥0∞) + (s : ℝ≥0∞)) '' R)
        = sInf ((fun y : ℝ≥0∞ ↦ y + (s : ℝ≥0∞)) '' ((fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' R)) := by
          rw [Set.image_image]
    _ = (sInf ((fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' R)) + (s : ℝ≥0∞) := by
          rw [sInf_image, ← ENNReal.sInf_add]

/-- Translating visits to `a` by `u` adds `u` to the right end of the gap and shifts its left end by
`u`. -/
private lemma gapEnd_translate (C : Set ℝ≥0) (u r : ℝ≥0) :
    gapEnd C (u + r) = (u : ℝ≥0∞) + gapEnd {v | u + v ∈ C} r := by
  let R : Set ℝ≥0 := {v | r < v ∧ u + v ∈ C}
  let T : Set ℝ≥0 := {t | u + r < t ∧ t ∈ C}
  have hset : ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' T) =
      (fun v : ℝ≥0 ↦ (u : ℝ≥0∞) + (v : ℝ≥0∞)) '' R := by
    ext y
    constructor
    · rintro ⟨t, ⟨hut, htC⟩, rfl⟩
      have hutle : u ≤ t := le_trans (le_add_right le_rfl) (le_of_lt hut)
      refine ⟨t - u, ⟨?_, ?_⟩, ?_⟩
      · rw [← NNReal.coe_lt_coe, NNReal.coe_sub hutle]
        have hR : (u : ℝ) + (r : ℝ) < (t : ℝ) := NNReal.coe_lt_coe.mpr hut
        linarith
      · rwa [add_tsub_cancel_of_le hutle]
      · change (u : ℝ≥0∞) + ((t - u : ℝ≥0) : ℝ≥0∞) = (t : ℝ≥0∞)
        rw [← ENNReal.coe_add, add_tsub_cancel_of_le hutle]
    · rintro ⟨v, ⟨hrv, huvC⟩, rfl⟩
      exact ⟨u + v, ⟨add_lt_add_right hrv u, huvC⟩, ENNReal.coe_add u v⟩
  unfold gapEnd
  rw [hset]
  calc
    sInf ((fun v : ℝ≥0 ↦ (u : ℝ≥0∞) + (v : ℝ≥0∞)) '' R)
        = sInf ((fun y : ℝ≥0∞ ↦ (u : ℝ≥0∞) + y) '' ((fun v : ℝ≥0 ↦ (v : ℝ≥0∞)) '' R)) := by
          rw [Set.image_image]
    _ = (u : ℝ≥0∞) + sInf ((fun v : ℝ≥0 ↦ (v : ℝ≥0∞)) '' R) := by
          rw [sInf_image, ← ENNReal.add_sInf]

/-- Translating visits by `u` adds `u` to both ends of the gaps. -/
private lemma gapEnd_shift_start {S : Type*} [TopologicalSpace S] (x : CadlagPath S) (a : S) (u r : ℝ≥0) :
    gapEnd (x.timesAt a) (u + r) = (u : ℝ≥0∞) + gapEnd ((x.shift u).timesAt a) r := by
  have hC' : (x.shift u).timesAt a = {v : ℝ≥0 | u + v ∈ x.timesAt a} := by
    ext v
    change x.1 (v + u) = a ↔ x.1 (u + v) = a
    rw [add_comm]
  rw [gapEnd_translate (x.timesAt a) u r, ← hC']

/-- The right end of a gap beginning strictly before a visit is at most that visit. -/
private lemma gapEnd_le_of_lt_of_mem {C : Set ℝ≥0} {s u : ℝ≥0} (hsu : s < u) (hu : u ∈ C) :
    gapEnd C s ≤ (u : ℝ≥0∞) :=
  sInf_le ⟨u, ⟨hsu, hu⟩, rfl⟩

/-- Adding `u` maps the closure of translated visits into the closure of the original visits. -/
private lemma add_mem_closure_of_mem_closure_translate {C : Set ℝ≥0} {u r : ℝ≥0}
    (hr : r ∈ closure {v : ℝ≥0 | u + v ∈ C}) : u + r ∈ closure C := by
  rw [mem_closure_iff_nhds] at hr ⊢
  intro t ht
  have hcont : ContinuousAt (fun v : ℝ≥0 ↦ u + v) r :=
    (continuous_const_add u).continuousAt
  have hpre : (fun v : ℝ≥0 ↦ u + v) ⁻¹' t ∈ 𝓝 r := hcont.preimage_mem_nhds ht
  obtain ⟨v, hvt, hvc⟩ := hr _ hpre
  exact ⟨u + v, hvt, hvc⟩

/-- Subtracting `u` maps the closure of visits after `u` into the closure of translated visits. -/
private lemma sub_mem_closure_translate {C : Set ℝ≥0} {u s : ℝ≥0} (hu : u ∈ C)
    (hs : s ∈ closure C) (hus : u ≤ s) : s - u ∈ closure {v : ℝ≥0 | u + v ∈ C} := by
  rw [mem_closure_iff_nhds] at hs
  by_cases hsu : s = u
  · subst s
    have h0 : (0 : ℝ≥0) ∈ {v : ℝ≥0 | u + v ∈ C} := by simpa using hu
    simpa using subset_closure h0
  · rw [mem_closure_iff_nhds]
    have huslt : u < s := lt_of_le_of_ne hus (Ne.symm hsu)
    intro o ho
    have hcont : ContinuousAt (fun t : ℝ≥0 ↦ t - u) s :=
      (continuous_sub_right u).continuousAt
    have hpre : (fun t : ℝ≥0 ↦ t - u) ⁻¹' o ∈ 𝓝 s := hcont.preimage_mem_nhds ho
    have hmem : Set.Ioi u ∩ (fun t : ℝ≥0 ↦ t - u) ⁻¹' o ∈ 𝓝 s :=
      Filter.inter_mem (isOpen_Ioi.mem_nhds huslt) hpre
    obtain ⟨t, ⟨htu, hto⟩, htC⟩ := hs _ hmem
    have hul : u ≤ t := htu.le
    refine ⟨t - u, hto, ?_⟩
    change u + (t - u) ∈ C
    rw [add_tsub_cancel_of_le hul]
    exact htC

/-- Translating visits by `u` bijects the gap starts of the shifted path with the gap starts at or
after `u`. -/
private lemma gapStarts_shift_start {C : Set ℝ≥0} {u r : ℝ≥0} (hu : u ∈ C) :
    r ∈ gapStarts {v : ℝ≥0 | u + v ∈ C} ↔ u + r ∈ gapStarts C := by
  constructor
  · intro hr
    have hr_cl : r ∈ closure {v : ℝ≥0 | u + v ∈ C} := hr.1
    have hr_lt : r < gapEnd {v : ℝ≥0 | u + v ∈ C} r := hr.2
    refine ⟨add_mem_closure_of_mem_closure_translate hr_cl, ?_⟩
    have hlt : (u : ℝ≥0∞) + (r : ℝ≥0∞) <
        (u : ℝ≥0∞) + gapEnd {v : ℝ≥0 | u + v ∈ C} r :=
      ENNReal.add_lt_add_left (by simp) hr_lt
    simpa [gapEnd_translate C u r] using hlt
  · intro hr
    have hr_cl : u + r ∈ closure C := hr.1
    have hr_lt : (u + r : ℝ≥0∞) < gapEnd C (u + r) := hr.2
    constructor
    · have h := sub_mem_closure_translate hu hr_cl (le_self_add (a := u) (b := r))
      simpa [add_comm r u] using h
      -- maybe need (u+r)-u = r
    · rw [gapEnd_translate C u r] at hr_lt
      exact (ENNReal.add_lt_add_iff_left (by simp)).mp hr_lt

/-- The visits of the shifted path are the visits of the original path translated by `u`. -/
private lemma shift_timesAt_eq {S : Type*} [TopologicalSpace S] (x : CadlagPath S) (a : S) (u : ℝ≥0) :
    (x.shift u).timesAt a = {v : ℝ≥0 | u + v ∈ x.timesAt a} := by
  ext v
  change x.1 (v + u) = a ↔ x.1 (u + v) = a
  rw [add_comm]

/-- The excursion on the gap of a shifted path is the excursion of the original path at the
translated start. -/
private lemma excursionFrom_shift_start {S : Type*} [TopologicalSpace S] {x : CadlagPath S} {a : S}
    {u r : ℝ≥0} :
    (x.shift u).excursionFrom a r = x.excursionFrom a (u + r) := by
  unfold CadlagPath.excursionFrom
  rw [Kallenberg.Internal.ErgodicTheory.shift_shift_cadlagPath, add_comm]

/-- Translating by a visit `u` bijects the gap starts of the shifted path with the original gap
starts. -/
private lemma gapStarts_shift_iff {S : Type*} [TopologicalSpace S] {x : CadlagPath S} {a : S}
    {u : ℝ≥0} (hu : x.1 u = a) (r : ℝ≥0) :
    r ∈ gapStarts ((x.shift u).timesAt a) ↔ u + r ∈ gapStarts (x.timesAt a) := by
  have huC : u ∈ x.timesAt a := hu
  rw [shift_timesAt_eq]
  exact gapStarts_shift_start huC

/-- Shifting a path shifts the length of the excursion at `0` to the time added to the gap end. -/
private lemma excursionLength_shift {S : Type*} [TopologicalSpace S] (x : CadlagPath S) (a : S) (s : ℝ≥0) :
    (s : ℝ≥0∞) + (x.shift s).excursionLength a = gapEnd (x.timesAt a) s := by
  rw [CadlagPath.excursionLength, add_comm]
  exact (gapEnd_shift x a s).symm

/-- Absorbing a path at `a` at a positive excursion length preserves that length. -/
private lemma absorbAt_excursionLength_of_pos {S : Type*} [TopologicalSpace S] (u : CadlagPath S) (a : S)
    (hL : 0 < u.excursionLength a) :
    (u.absorbAt a).excursionLength a = u.excursionLength a := by
  apply le_antisymm
  · by_cases htop : u.excursionLength a = ⊤
    · rw [htop]
      exact le_top
    · have hmem : u.excursionLength a ∈ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
          {t | 0 < t ∧ t ∈ (u.absorbAt a).timesAt a} := by
        refine ⟨(u.excursionLength a).toNNReal,
          ⟨ENNReal.toNNReal_pos (ne_of_gt hL) htop, ?_⟩, ENNReal.coe_toNNReal htop⟩
        change (if (((u.excursionLength a).toNNReal : ℝ≥0) : ℝ≥0∞) < u.excursionLength a
          then u.1 (u.excursionLength a).toNNReal else a) = a
        rw [ENNReal.coe_toNNReal htop, ite_eq_right (lt_irrefl _)]
      calc
        (u.absorbAt a).excursionLength a
            = sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
                {t | 0 < t ∧ t ∈ (u.absorbAt a).timesAt a}) := rfl
        _ ≤ u.excursionLength a := sInf_le hmem
  · apply le_sInf
    rintro y ⟨r, ⟨hr0, hrC⟩, rfl⟩
    by_cases hr : (r : ℝ≥0∞) < u.excursionLength a
    · have hur : u.1 r = a := by
        change (if (r : ℝ≥0∞) < u.excursionLength a then u.1 r else a) = a at hrC
        rwa [ite_eq_left hr] at hrC
      have hmem : (r : ℝ≥0∞) ∈ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) ''
          {t | 0 < t ∧ t ∈ u.timesAt a} :=
        ⟨r, ⟨hr0, hur⟩, rfl⟩
      simpa only [CadlagPath.excursionLength, gapEnd] using sInf_le hmem
    · exact le_of_not_gt hr

/-- The visit times of a cadlag path at `a` are right-closed in a T1 space. -/
private lemma timesAt_rightClosed {S : Type*} [TopologicalSpace S] [T1Space S]
    (x : CadlagPath S) (a : S) :
    ∀ t : ℝ≥0, (∃ᶠ s in 𝓝[>] t, s ∈ x.timesAt a) → t ∈ x.timesAt a := by
  intro t hfr
  have hfr' : ∃ᶠ r in 𝓝[>] t, x.1 r ∈ ({a} : Set S) := by
    simpa [CadlagPath.timesAt] using hfr
  have hmem : x.1 t ∈ ({a} : Set S) :=
    isClosed_singleton.mem_of_frequently_of_tendsto hfr' (x.2.isRightContinuous t)
  simpa [CadlagPath.timesAt] using hmem

/-- If the right end of a gap is finite, the path is at `a` there. -/
private lemma timesAt_gapEnd_toNNReal {S : Type*} [TopologicalSpace S] [T1Space S]
    {x : CadlagPath S} {a : S} {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt a))
    (hne : gapEnd (x.timesAt a) s ≠ ⊤) :
    x.1 (gapEnd (x.timesAt a) s).toNNReal = a := by
  let C : Set ℝ≥0 := x.timesAt a
  let t : ℝ≥0 := (gapEnd C s).toNNReal
  have htco : (t : ℝ≥0∞) = gapEnd C s := ENNReal.coe_toNNReal hne
  have hstE : (s : ℝ≥0∞) < (t : ℝ≥0∞) := by
    rw [htco]
    exact hs.2
  have hst : s < t := by
    rw [← NNReal.coe_lt_coe]
    exact ENNReal.coe_lt_coe.mp hstE
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  have hset : {v : ℝ≥0 | u ≤ v ∧ v ∈ C} = {v : ℝ≥0 | s < v ∧ v ∈ C} := by
    ext v
    constructor
    · rintro ⟨huv, hvC⟩
      exact ⟨lt_of_lt_of_le hsu huv, hvC⟩
    · rintro ⟨hsv, hvC⟩
      have hleE : (t : ℝ≥0∞) ≤ (v : ℝ≥0∞) := by
        rw [htco]
        exact sInf_le ⟨v, ⟨hsv, hvC⟩, rfl⟩
      have htv : t ≤ v := ENNReal.coe_le_coe.mp hleE
      exact ⟨le_trans (le_of_lt hut) htv, hvC⟩
  have hentry : entryTime C u = (t : WithTop ℝ≥0) := by
    unfold entryTime
    rw [hset]
    change gapEnd C s = (t : ℝ≥0∞)
    exact htco.symm
  have hmem : t ∈ C :=
    (entryTime_mem_and_eq_self_iff (timesAt_rightClosed x a) u).1 t hentry
  exact hmem

/-- Check of `CadlagPath.excursionFrom`: on a gap with left end `s` and right end `τ`, the excursion
is the book's `θ_s x^τ`: its value at the time `r` is `x_{(s + r) ∧ τ}`. The reason is that
`x_τ = a` if `τ < ∞`, by right-continuity. -/
theorem excursionFrom_apply {S : Type*} [TopologicalSpace S] [T1Space S] {a : S} {x : CadlagPath S} {s : ℝ≥0}
    (hs : s ∈ gapStarts (x.timesAt a)) (r : ℝ≥0) :
    (x.excursionFrom a s).1 r = x.1 (min ((s + r : ℝ≥0) : ℝ≥0∞) (gapEnd (x.timesAt a) s)).toNNReal := by
  let C : Set ℝ≥0 := x.timesAt a
  let L : ℝ≥0∞ := (x.shift s).excursionLength a
  have hgap : (s : ℝ≥0∞) + L = gapEnd C s := excursionLength_shift x a s
  change (if (r : ℝ≥0∞) < L then x.1 (r + s) else a) =
    x.1 (min ((s + r : ℝ≥0) : ℝ≥0∞) (gapEnd C s)).toNNReal
  by_cases hr : (r : ℝ≥0∞) < L
  · have hlt : ((s + r : ℝ≥0) : ℝ≥0∞) < gapEnd C s := by
      rw [ENNReal.coe_add, ← hgap]
      exact ENNReal.add_lt_add_left (by simp) hr
    rw [ite_eq_left hr, min_eq_left (le_of_lt hlt), ENNReal.toNNReal_coe, add_comm]
  · have hge : gapEnd C s ≤ ((s + r : ℝ≥0) : ℝ≥0∞) := by
      rw [← hgap, ENNReal.coe_add]
      exact add_le_add_right (le_of_not_gt hr) (s : ℝ≥0∞)
    have hLtop : L ≠ ⊤ := ne_top_of_le_ne_top (by simp) (le_of_not_gt hr)
    have hnetop : gapEnd C s ≠ ⊤ := by
      rw [← hgap]
      exact ENNReal.add_ne_top.2 ⟨by simp, hLtop⟩
    rw [ite_eq_right hr, min_eq_right hge]
    exact (timesAt_gapEnd_toNNReal hs hnetop).symm

/-- Check of `excursionPaths` and `CadlagPath.excursionLength`: the excursion on a gap `(s, τ)` is
in `D₀`, and its length is `τ - s`. -/
theorem excursionFrom_mem_excursionPaths {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S} {s : ℝ≥0}
    (hs : s ∈ gapStarts (x.timesAt a)) :
    x.excursionFrom a s ∈ excursionPaths a ∧ s + (x.excursionFrom a s).excursionLength a = gapEnd (x.timesAt a) s := by
  have hgap : (s : ℝ≥0∞) + (x.shift s).excursionLength a = gapEnd (x.timesAt a) s :=
    excursionLength_shift x a s
  have hslt : (s : ℝ≥0∞) < gapEnd (x.timesAt a) s := hs.2
  have hLpos : 0 < (x.shift s).excursionLength a := by
    by_contra h
    have hL0 : (x.shift s).excursionLength a = 0 := le_antisymm (le_of_not_gt h) bot_le
    rw [hL0, add_zero] at hgap
    exact (lt_irrefl (s : ℝ≥0∞)) (hgap ▸ hslt)
  have hlen : (x.excursionFrom a s).excursionLength a = (x.shift s).excursionLength a :=
    absorbAt_excursionLength_of_pos (x.shift s) a hLpos
  constructor
  · refine ⟨?_, ?_⟩
    · simpa [hlen] using hLpos
    · intro t ht
      rw [hlen] at ht
      change (if (t : ℝ≥0∞) < (x.shift s).excursionLength a then (x.shift s).1 t else a) = a
      rw [ite_eq_right (not_lt.mpr ht)]
  · rw [hlen]
    exact hgap

/-- Check of `longExcursions`: `D_0` is the whole excursion space. -/
theorem longExcursions_zero {S : Type*} [TopologicalSpace S] {a : S} :
    longExcursions a 0 = excursionPaths a := by
  ext u
  simp only [longExcursions, excursionPaths, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hpos, htail⟩, _⟩
    exact ⟨hpos, htail⟩
  · rintro ⟨hpos, htail⟩
    exact ⟨⟨hpos, htail⟩, hpos⟩

/-- Check of `CadlagPath.longExcursionCount`: it is the number of the gaps longer than `h`, the
infinite one included. -/
theorem longExcursionCount_eq_encard {S : Type*} [TopologicalSpace S] {a : S}
    (x : CadlagPath S) (h : ℝ≥0) :
    x.longExcursionCount a h = (longGapStarts (x.timesAt a) h).encard := by
  unfold CadlagPath.longExcursionCount CadlagPath.excursionCount
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, le_top, true_and]
  constructor
  · rintro ⟨hs, hmem⟩
    refine ⟨hs, ?_⟩
    simp only [longExcursions, Set.mem_ofPred_eq] at hmem
    have hlen := (excursionFrom_mem_excursionPaths hs).2
    have hlt : (h : ℝ≥0∞) < (x.excursionFrom a s).excursionLength a := hmem.2
    change ((s + h : ℝ≥0) : ℝ≥0∞) < gapEnd (x.timesAt a) s
    rw [ENNReal.coe_add, ← hlen]
    exact ENNReal.add_lt_add_left (by simp) hlt
  · rintro ⟨hs, hlt⟩
    refine ⟨hs, ?_⟩
    have hlen := (excursionFrom_mem_excursionPaths hs).2
    rw [← hlen] at hlt
    have hmemlt : (h : ℝ≥0∞) < (x.excursionFrom a s).excursionLength a :=
      (ENNReal.add_lt_add_iff_left (by simp)).mp hlt
    exact ⟨(excursionFrom_mem_excursionPaths hs).1, hmemlt⟩

/-- Check of `returnTime` against `inf {t > 0 ; x_t = a}`: if the closure of `Ξ` is perfect and
`0 ∈ Ξ`, then the second one is always `0`. So Lemma 29.10 (iii) would fail with the first return
time in place of the recurrence time. -/
theorem excursionLength_eq_zero_of_perfect_closure {S : Type*} [TopologicalSpace S] {a : S}
    {x : CadlagPath S} (hx : Perfect (closure (x.timesAt a))) (h0 : x.1 0 = a) :
    x.excursionLength a = 0 := by
  by_contra hL
  have hLpos : 0 < x.excursionLength a := lt_of_le_of_ne bot_le (Ne.symm hL)
  obtain ⟨c, hc0, hcL⟩ := exists_between hLpos
  have hctop : c ≠ ⊤ := ne_top_of_lt hcL
  let δ : ℝ≥0 := c.toNNReal
  have hδco : (δ : ℝ≥0∞) = c := ENNReal.coe_toNNReal hctop
  have hδpos : 0 < δ := by
    rw [← ENNReal.coe_pos, hδco]
    exact hc0
  have hδL : (δ : ℝ≥0∞) < x.excursionLength a := by rwa [hδco]
  let C : Set ℝ≥0 := x.timesAt a
  have hsub : C ⊆ ({0} : Set ℝ≥0) ∪ Set.Ici δ := by
    intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · right
      have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      by_contra hδt
      have htδ : t < δ := not_le.mp hδt
      have hle : x.excursionLength a ≤ (t : ℝ≥0∞) := by
        change gapEnd C 0 ≤ (t : ℝ≥0∞)
        exact sInf_le ⟨t, ⟨htpos, ht⟩, rfl⟩
      exact (not_lt_of_ge hle) (lt_trans (ENNReal.coe_lt_coe.mpr htδ) hδL)
  have hclosed : IsClosed (({0} : Set ℝ≥0) ∪ Set.Ici δ) :=
    isClosed_singleton.union isClosed_Ici
  have hclsub : closure C ⊆ ({0} : Set ℝ≥0) ∪ Set.Ici δ := closure_minimal hsub hclosed
  have h0C : (0 : ℝ≥0) ∈ C := by
    simpa [C, CadlagPath.timesAt] using h0
  have h0cl : (0 : ℝ≥0) ∈ closure C := subset_closure h0C
  have hinter : Set.Iio δ ∩ closure C = {0} := by
    ext y
    constructor
    · rintro ⟨hy, hycl⟩
      rcases hclsub hycl with rfl | hδy
      · rfl
      · exact absurd hy (not_lt_of_ge hδy)
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hδpos, h0cl⟩
  have hIio : Set.Iio δ ∈ 𝓝 (0 : ℝ≥0) := isOpen_Iio.mem_nhds hδpos
  obtain ⟨y, hy, hyne⟩ := (preperfect_iff_nhds.mp hx.acc) 0 h0cl (Set.Iio δ) hIio
  have hy0 : y = 0 := by
    have hy' : y ∈ Set.Iio δ ∩ closure C := hy
    rw [hinter] at hy'
    exact Set.mem_singleton_iff.mp hy'
  exact hyne hy0

/-- The count of excursions completed after `u + t` splits into those completed by `u` and the
shifted count at `t`. -/
private lemma excursionCount_shift {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S} {u : ℝ≥0}
    (hu : x.1 u = a) (t : ℝ≥0) (A : Set (CadlagPath S)) :
    x.excursionCount a (u + t : ℝ≥0∞) A =
      x.excursionCount a (u : ℝ≥0∞) A + (x.shift u).excursionCount a (t : ℝ≥0∞) A := by
  let C : Set ℝ≥0 := x.timesAt a
  let C' : Set ℝ≥0 := (x.shift u).timesAt a
  let S : Set ℝ≥0 := {s ∈ gapStarts C |
    gapEnd C s ≤ (u : ℝ≥0∞) + (t : ℝ≥0∞) ∧ x.excursionFrom a s ∈ A}
  let S0 : Set ℝ≥0 := {s ∈ gapStarts C |
    gapEnd C s ≤ (u : ℝ≥0∞) ∧ x.excursionFrom a s ∈ A}
  let S1 : Set ℝ≥0 := {r ∈ gapStarts C' |
    gapEnd C' r ≤ (t : ℝ≥0∞) ∧ (x.shift u).excursionFrom a r ∈ A}
  change S.encard = S0.encard + S1.encard
  have huC : u ∈ C := hu
  have hS : S = S0 ∪ (fun r : ℝ≥0 => u + r) '' S1 := by
    ext s
    constructor
    · intro hs
      rcases hs with ⟨hs_start, hs_end, hs_mark⟩
      by_cases hsu : s < u
      · left
        exact ⟨hs_start, gapEnd_le_of_lt_of_mem hsu huC, hs_mark⟩
      · right
        have hule : u ≤ s := le_of_not_gt hsu
        let r : ℝ≥0 := s - u
        have hr_add : u + r = s := by
          dsimp [r]
          exact add_tsub_cancel_of_le hule
        have hr_start : r ∈ gapStarts C' := by
          have hstart : u + r ∈ gapStarts C := by rwa [hr_add]
          exact (gapStarts_shift_iff hu r).mpr hstart
        have hr_end : gapEnd C' r ≤ (t : ℝ≥0∞) := by
          have hle : (u : ℝ≥0∞) + gapEnd C' r ≤ (u : ℝ≥0∞) + (t : ℝ≥0∞) := by
            calc (u : ℝ≥0∞) + gapEnd C' r
                = gapEnd C (u + r) := (gapEnd_shift_start x a u r).symm
              _ = gapEnd C s := by rw [hr_add]
              _ ≤ (u : ℝ≥0∞) + (t : ℝ≥0∞) := hs_end
          exact (ENNReal.add_le_add_iff_left (by simp)).mp hle
        have hr_mark : (x.shift u).excursionFrom a r ∈ A := by
          rwa [excursionFrom_shift_start, hr_add]
        exact ⟨r, ⟨hr_start, hr_end, hr_mark⟩, hr_add⟩
    · rintro (hs0 | ⟨r, hr1, rfl⟩)
      · rcases hs0 with ⟨hs_start, hs_end, hs_mark⟩
        exact ⟨hs_start, le_trans hs_end le_self_add, hs_mark⟩
      · rcases hr1 with ⟨hr_start, hr_end, hr_mark⟩
        refine ⟨(gapStarts_shift_iff hu r).mp hr_start, ?_, ?_⟩
        · rw [gapEnd_shift_start x a u r]
          exact add_le_add_right hr_end (u : ℝ≥0∞)
        · rw [← excursionFrom_shift_start (u := u) (r := r)]
          exact hr_mark
  have hdisj : Disjoint S0 ((fun r : ℝ≥0 => u + r) '' S1) := by
    rw [Set.disjoint_left]
    rintro s hs0 ⟨r, hr1, rfl⟩
    rcases hs0 with ⟨_, hs0_end, _⟩
    have hstartC : u + r ∈ gapStarts C := (gapStarts_shift_iff hu r).mp hr1.1
    have hle : (u : ℝ≥0∞) ≤ ((u + r : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (le_self_add (a := u) (b := r))
    exact absurd (lt_of_lt_of_le hstartC.2 hs0_end) (not_lt_of_ge hle)
  rw [hS, Set.encard_union_eq hdisj]
  congr 1
  have hinj : Set.InjOn (fun r : ℝ≥0 => u + r) S1 := by
    intro p q _ _ hpq
    exact add_left_cancel hpq
  exact Set.InjOn.encard_image hinj

/-- Translating the path at a visit `u` translates the gap starts, their right ends and the
excursions, and decomposes the completed excursion counts at `u + t`. -/
theorem shift_gaps {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S} {u : ℝ≥0} (hu : x.1 u = a) :
    (∀ s ∈ gapStarts (x.timesAt a), s < u → gapEnd (x.timesAt a) s ≤ (u : ℝ≥0∞)) ∧
    (∀ r : ℝ≥0, r ∈ gapStarts ((x.shift u).timesAt a) ↔ u + r ∈ gapStarts (x.timesAt a)) ∧
    (∀ r : ℝ≥0, r ∈ gapStarts ((x.shift u).timesAt a) →
      gapEnd (x.timesAt a) (u + r) = (u : ℝ≥0∞) + gapEnd ((x.shift u).timesAt a) r ∧
      x.excursionFrom a (u + r) = (x.shift u).excursionFrom a r) ∧
    (∀ (t : ℝ≥0) (A : Set (CadlagPath S)),
      x.excursionCount a (u + t : ℝ≥0∞) A =
        x.excursionCount a (u : ℝ≥0∞) A + (x.shift u).excursionCount a (t : ℝ≥0∞) A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s _ hsu
    exact gapEnd_le_of_lt_of_mem hsu (show u ∈ x.timesAt a from hu)
  · intro r
    exact gapStarts_shift_iff hu r
  · intro r _
    exact ⟨gapEnd_shift_start x a u r, excursionFrom_shift_start.symm⟩
  · intro t A
    exact excursionCount_shift hu t A

end Kallenberg.Internal.LocalTime
