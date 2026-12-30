/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.LineLimit
import Kallenberg.Internal.OneDimensionalDiffusions.LeftTests
import Kallenberg.Internal.OneDimensionalDiffusions.RightTests

/-! # Auxiliary results: Recurrent limits at reflecting ends

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Limits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

private lemma mem_image_of_isReflectingPoint (hP : IsRegularDiffusion I P) {e : EReal}
    (he : IsReflectingPoint P e) : e ∈ ((↑) '' I : Set EReal) :=
  (isReflectingPoint_iff_not_isAbsorbingPoint hP e).2 he

private lemma mem_I_of_isReflectingPoint (hP : IsRegularDiffusion I P) {l : ℝ}
    (hl : IsReflectingPoint P (l : EReal)) : l ∈ I := by
  obtain ⟨x, hxI, hxl⟩ := mem_image_of_isReflectingPoint hP hl
  exact EReal.coe_injective hxl ▸ hxI

private lemma eq_Ici_of_interior_eq_Ioi (hP : IsRegularDiffusion I P) {l : ℝ}
    (hI : interior I = Set.Ioi l) (hl : IsReflectingPoint P (l : EReal)) : I = Set.Ici l := by
  have hl_mem : l ∈ I := mem_I_of_isReflectingPoint hP hl
  ext y
  constructor
  · intro hy
    by_contra hnot
    have hyl : y < l := not_le.mp hnot
    have hIcc_sub : Set.Icc y l ⊆ I := hP.ordConnected.out' hy hl_mem
    let z : ℝ := (y + l) / 2
    have hz_Ioo : z ∈ Set.Ioo y l := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hz_int : z ∈ interior I :=
      interior_maximal (fun w hw => hIcc_sub ⟨hw.1.le, hw.2.le⟩) isOpen_Ioo hz_Ioo
    have hlz : l < z := by
      rw [hI] at hz_int
      exact hz_int
    linarith [hz_Ioo.2]
  · intro hy
    rw [Set.mem_Ici] at hy
    rcases lt_or_eq_of_le hy with hlt | rfl
    · have hy_int : y ∈ interior I := by
        rw [hI]
        exact hlt
      exact interior_subset hy_int
    · exact hl_mem

private lemma eq_Icc_of_interior_eq_Ioo (hP : IsRegularDiffusion I P) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsReflectingPoint P (l : EReal))
    (hr : IsReflectingPoint P (r : EReal)) : I = Set.Icc l r := by
  have hl_mem : l ∈ I := mem_I_of_isReflectingPoint hP hl
  have hr_mem : r ∈ I := mem_I_of_isReflectingPoint hP hr
  ext y
  constructor
  · intro hy
    constructor
    · by_contra hnot
      have hyl : y < l := not_le.mp hnot
      have hIcc_sub : Set.Icc y l ⊆ I := hP.ordConnected.out' hy hl_mem
      let z : ℝ := (y + l) / 2
      have hz_Ioo : z ∈ Set.Ioo y l := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hz_int : z ∈ interior I :=
        interior_maximal (fun w hw => hIcc_sub ⟨hw.1.le, hw.2.le⟩) isOpen_Ioo hz_Ioo
      have hlz : l < z := by
        rw [hI] at hz_int
        exact hz_int.1
      linarith [hz_Ioo.2]
    · by_contra hnot
      have hry : r < y := not_le.mp hnot
      have hIcc_sub : Set.Icc r y ⊆ I := hP.ordConnected.out' hr_mem hy
      let z : ℝ := (r + y) / 2
      have hz_Ioo : z ∈ Set.Ioo r y := ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      have hz_int : z ∈ interior I :=
        interior_maximal (fun w hw => hIcc_sub ⟨hw.1.le, hw.2.le⟩) isOpen_Ioo hz_Ioo
      have hzr : z < r := by
        rw [hI] at hz_int
        exact hz_int.2
      linarith [hz_Ioo.1]
  · intro hy
    exact hP.ordConnected.out' hl_mem hr_mem hy

private lemma isGLB_image_Icc {l r : ℝ} (hlr : l ≤ r) :
    IsGLB ((↑) '' Set.Icc l r : Set EReal) (l : EReal) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr hx.1
  · intro b hb
    exact hb ⟨l, ⟨le_rfl, hlr⟩, rfl⟩

private lemma isLUB_image_Icc {l r : ℝ} (hlr : l ≤ r) :
    IsLUB ((↑) '' Set.Icc l r : Set EReal) (r : EReal) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr hx.2
  · intro b hb
    exact hb ⟨r, ⟨hlr, le_rfl⟩, rfl⟩

private lemma measure_singleton_lt_top_of_isTimeChangeMeasure (hν : IsTimeChangeMeasure I P ν)
    {u : ℝ} (hu : u ∈ interior I) : ν {u} < ∞ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
  let v : ℝ := u - ε / 2
  have hv_int : v ∈ interior I := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : v - u = -(ε / 2) := by dsimp [v]; ring
    rw [hdist, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hvu : v < u := by dsimp [v]; linarith
  have hIcc_fin : ν (Set.Icc v u) < ∞ := (hν.measure_Icc v hv_int u hu hvu).2
  calc ν {u} ≤ ν (Set.Icc v u) :=
        measure_mono (Set.singleton_subset_iff.mpr ⟨hvu.le, le_rfl⟩)
    _ < ∞ := hIcc_fin

/-- [kallenberg2021], Theorem 33.15, case `[[0, ∞)`, for a half-line with endpoint `l`: if `l` is
reflecting, then the diffusion is `ν`-ergodic if `ν` is bounded, and otherwise null-recurrent. -/
theorem isErgodicDiffusion_or_isNullRecurrentDiffusion_halfLine (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {l : ℝ}
    (hI : interior I = Set.Ioi l) (hl : IsReflectingPoint P l) :
    (ν I < ∞ → IsErgodicDiffusion I P ν) ∧ (ν I = ∞ → IsNullRecurrentDiffusion I P) := by
  have hs : IsOnNaturalScale I P := isOnNaturalScale_of_isTimeChangeMeasure hP hν
  have hIeq : I = Set.Ici l := eq_Ici_of_interior_eq_Ioi hP hI hl
  have hr : IsRecurrentDiffusion I P := by
    rw [NaturalReturn.classify hP hs]
    refine ⟨?_, ?_⟩
    · rw [hIeq]
      exact isClosed_Ici
    · intro e he
      have hcl : closure I = Set.Ici l := by
        rw [hIeq]
        exact isClosed_Ici.closure_eq
      have he_cl : l ≤ e := by
        have he_mem : e ∈ closure I := he.1
        rwa [hcl, Set.mem_Ici] at he_mem
      have he_not_lt : ¬ l < e := by
        intro hlt
        exact he.2 (by rw [hI]; exact hlt)
      have hel : e = l := le_antisymm (le_of_not_gt he_not_lt) he_cl
      subst hel
      exact hl
  exact LineLimit.dichotomy hP hr hν

/-- [kallenberg2021], Theorem 33.15, case `[[0, 1]]`, for a bounded interval with endpoints `l < r`:
if both are reflecting, then the diffusion is `ν`-ergodic. The measure `ν` is then bounded. -/
theorem isErgodicDiffusion_of_isReflectingPoint (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) {l r : ℝ}
    (hI : interior I = Set.Ioo l r) (hl : IsReflectingPoint P l) (hr : IsReflectingPoint P r) : IsErgodicDiffusion I P ν := by
  obtain ⟨u, hu_int⟩ := hP.nonempty_interior
  have hu : u ∈ Set.Ioo l r := by rwa [hI] at hu_int
  have hlr : l < r := lt_trans hu.1 hu.2
  have hl_mem : l ∈ I := mem_I_of_isReflectingPoint hP hl
  have hr_mem : r ∈ I := mem_I_of_isReflectingPoint hP hr
  have hIeq : I = Set.Icc l r := eq_Icc_of_interior_eq_Ioo hP hI hl hr
  have hs : IsOnNaturalScale I P := isOnNaturalScale_of_isTimeChangeMeasure hP hν
  have hrec : IsRecurrentDiffusion I P := by
    rw [NaturalReturn.classify hP hs]
    refine ⟨?_, ?_⟩
    · rw [hIeq]
      exact isClosed_Icc
    · intro e he
      have hcl : closure I = Set.Icc l r := by
        rw [hIeq]
        exact closure_Icc l r
      have he_cl : e ∈ Set.Icc l r := hcl ▸ he.1
      have he_not_int : e ∉ Set.Ioo l r := by
        intro hint
        exact he.2 (hI ▸ hint)
      have helr : e = l ∨ e = r := by
        rcases eq_or_lt_of_le he_cl.1 with h | h
        · exact Or.inl h.symm
        · right
          have hnlt : ¬ e < r := fun hlt => he_not_int ⟨h, hlt⟩
          exact le_antisymm he_cl.2 (le_of_not_gt hnlt)
      rcases helr with rfl | rfl
      · exact hl
      · exact hr
  have hl_acc : IsAccessiblePoint I P (l : EReal) :=
    ⟨u, hu_int, hP.measure_firstHitTime_ne_zero u hu_int l hl_mem⟩
  have hr_acc : IsAccessiblePoint I P (r : EReal) :=
    ⟨u, hu_int, hP.measure_firstHitTime_ne_zero u hu_int r hr_mem⟩
  have hglb : IsGLB ((↑) '' I : Set EReal) (l : EReal) := by
    rw [hIeq]
    exact isGLB_image_Icc hlr.le
  have hlub : IsLUB ((↑) '' I : Set EReal) (r : EReal) := by
    rw [hIeq]
    exact isLUB_image_Icc hlr.le
  have hIio_fin : ν (Set.Iio u) < ∞ := by
    have hiff := (isAccessiblePoint_left_iff hP hν hglb hu_int).2.1
    exact (hiff.mp ⟨hl_acc, hl⟩).2
  have hIoi_fin : ν (Set.Ioi u) < ∞ := by
    have hiff := (isAccessiblePoint_right_iff hP hν hlub hu_int).2.1
    exact (hiff.mp ⟨hr_acc, hr⟩).2
  have hsing_fin : ν ({u} : Set ℝ) < ∞ :=
    measure_singleton_lt_top_of_isTimeChangeMeasure hν hu_int
  have hI_fin : ν I < ∞ := by
    have hsub : I ⊆ (Set.Iio u ∪ {u}) ∪ Set.Ioi u := by
      intro y _
      rcases lt_trichotomy y u with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr (by rw [heq]; exact Set.mem_singleton u))
      · exact Or.inr hgt
    have hle : ν I ≤ ν ((Set.Iio u ∪ {u}) ∪ Set.Ioi u) := measure_mono hsub
    have hfin1 : ν (Set.Iio u ∪ {u}) < ∞ := by
      have hsum : ν (Set.Iio u) + ν {u} < ∞ := ENNReal.add_lt_top.mpr ⟨hIio_fin, hsing_fin⟩
      exact lt_of_le_of_lt (measure_union_le (Set.Iio u) {u}) hsum
    have hfin : ν ((Set.Iio u ∪ {u}) ∪ Set.Ioi u) < ∞ := by
      have hsum : ν (Set.Iio u ∪ {u}) + ν (Set.Ioi u) < ∞ :=
        ENNReal.add_lt_top.mpr ⟨hfin1, hIoi_fin⟩
      exact lt_of_le_of_lt (measure_union_le (Set.Iio u ∪ {u}) (Set.Ioi u)) hsum
    exact lt_of_le_of_lt hle hfin
  exact (LineLimit.dichotomy hP hrec hν).1 hI_fin

end Kallenberg.Internal.OneDimensionalDiffusions
