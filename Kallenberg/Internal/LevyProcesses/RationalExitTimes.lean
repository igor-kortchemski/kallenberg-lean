/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Kallenberg.LevyProcesses.Definitions

/-! # Exit times read on rational times

The first time at which a continuous path exceeds a level is an infimum over rational times, hence
measurable. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The infimum of the nonnegative rational times at which a path exceeds the level `r`. -/
noncomputable def exitTimeRat (r : ℝ≥0) (w : ℝ≥0 → ℝ) : WithTop ℝ≥0 :=
  sInf ((fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) ''
    {q : ℚ | 0 ≤ q ∧ (r : ℝ) < w (Real.toNNReal q)})

/-- The rational exit time is a measurable function of the path. -/
lemma measurable_exitTimeRat (r : ℝ≥0) : Measurable (exitTimeRat r) := by
  classical
  apply measurable_of_Iio
  intro c
  cases c with
  | top =>
      change MeasurableSet {w : ℝ≥0 → ℝ | exitTimeRat r w < ⊤}
      have hset : {w : ℝ≥0 → ℝ | exitTimeRat r w < ⊤} =
          ⋃ q : ℚ, {w : ℝ≥0 → ℝ | 0 ≤ q ∧ (r : ℝ) < w (Real.toNNReal q)} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro h
          by_contra hne
          push Not at hne
          have hempty : {q : ℚ | 0 ≤ q ∧ (r : ℝ) < w (Real.toNNReal q)} = ∅ := by
            ext q
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hq0, hq⟩
            exact (not_lt_of_ge (hne q hq0)) hq
          have : exitTimeRat r w = ⊤ := by
            rw [exitTimeRat, hempty, Set.image_empty]
            exact WithTop.sInf_empty
          exact h.ne this
        · rintro ⟨q, hq0, hq⟩
          exact lt_of_le_of_lt (sInf_le ⟨q, ⟨hq0, hq⟩, rfl⟩)
            (WithTop.coe_lt_top (Real.toNNReal q))
      rw [hset]
      refine MeasurableSet.iUnion fun q ↦ ?_
      have hq0m : MeasurableSet {w : ℝ≥0 → ℝ | 0 ≤ q} := by
        by_cases h : 0 ≤ q <;> simp [h]
      exact hq0m.inter (measurableSet_lt measurable_const (measurable_pi_apply (Real.toNNReal q)))
  | coe u =>
      change MeasurableSet {w : ℝ≥0 → ℝ | exitTimeRat r w < (u : WithTop ℝ≥0)}
      have hset : {w : ℝ≥0 → ℝ | exitTimeRat r w < (u : WithTop ℝ≥0)} =
          ⋃ q : ℚ, {w : ℝ≥0 → ℝ | 0 ≤ q ∧ Real.toNNReal q < u ∧
            (r : ℝ) < w (Real.toNNReal q)} := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro h
          by_contra hne
          push Not at hne
          have hle : (u : WithTop ℝ≥0) ≤ exitTimeRat r w := by
            apply le_sInf
            rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
            exact WithTop.coe_le_coe.2
              (le_of_not_gt fun hqu ↦ (not_lt_of_ge (hne q hq0 hqu)) hq)
          exact not_lt_of_ge hle h
        · rintro ⟨q, hq0, hqu, hq⟩
          exact lt_of_le_of_lt (sInf_le ⟨q, ⟨hq0, hq⟩, rfl⟩)
            (WithTop.coe_lt_coe.2 hqu)
      rw [hset]
      refine MeasurableSet.iUnion fun q ↦ ?_
      have hq0m : MeasurableSet {w : ℝ≥0 → ℝ | 0 ≤ q} := by
        by_cases h : 0 ≤ q <;> simp [h]
      have hqum : MeasurableSet {w : ℝ≥0 → ℝ | Real.toNNReal q < u} := by
        by_cases h : Real.toNNReal q < u <;> simp [h]
      exact hq0m.inter (hqum.inter
        (measurableSet_lt measurable_const (measurable_pi_apply (Real.toNNReal q))))

/-- If a continuous path exceeds the level at time `t`, the infimum of the rational times at which
it exceeds the level is at most `t`. -/
lemma sInf_rat_image_le_of_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w)
    {r : ℝ≥0} (hw0 : w 0 ≤ (r : ℝ)) {t : ℝ≥0} (ht : (r : ℝ) < w t) :
    sInf ((fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) ''
      {q : ℚ | 0 ≤ q ∧ (r : ℝ) < w (Real.toNNReal q)}) ≤ (t : WithTop ℝ≥0) := by
  classical
  let Q : Set ℚ := {q : ℚ | 0 ≤ q ∧ (r : ℝ) < w (Real.toNNReal q)}
  have htpos : 0 < t := by
    by_contra h
    have ht0 : t = 0 := le_antisymm (not_lt.1 h) bot_le
    rw [ht0] at ht
    exact not_lt_of_ge hw0 ht
  have hev : ∀ᶠ s in 𝓝 t, (r : ℝ) < w s :=
    hw.continuousAt.eventually (lt_mem_nhds ht)
  obtain ⟨l, u, htu, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' (show ∃ l : ℝ≥0, l < t from ⟨0, htpos⟩)
      (show ∃ u : ℝ≥0, t < u from ⟨t + 1, lt_add_one t⟩)).1 hev
  have httu : t < u := htu.2
  obtain ⟨q0, hq0nonneg, hq0t, hq0u⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 httu
  have hq0mem : Real.toNNReal q0 ∈ Set.Ioo l u :=
    ⟨htu.1.trans hq0t, hq0u⟩
  have hQne : Q.Nonempty := ⟨q0, hq0nonneg, hsub hq0mem⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨q0, hq0⟩ := hQne
  have hne_top : sInf ((fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q) ≠ ⊤ := by
    intro h
    have hle := sInf_le (show ((Real.toNNReal q0 : ℝ≥0) : WithTop ℝ≥0) ∈
      (fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q from ⟨q0, hq0, rfl⟩)
    rw [h] at hle
    have heq : (⊤ : WithTop ℝ≥0) = (Real.toNNReal q0 : ℝ≥0) := le_antisymm hle le_top
    exact WithTop.coe_ne_top heq.symm
  cases hs : sInf ((fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q) with
  | top => exact hne_top hs
  | coe s =>
      rw [hs] at hnot
      have hts : t < s := WithTop.coe_lt_coe.1 hnot
      obtain ⟨q, hqnonneg, hqt, hqmin⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (lt_min hts httu)
      have hqmem : Real.toNNReal q ∈ Set.Ioo l u :=
        ⟨htu.1.trans hqt, hqmin.trans_le (min_le_right _ _)⟩
      have hqQ : q ∈ Q := ⟨hqnonneg, hsub hqmem⟩
      have hle := sInf_le (show ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) ∈
        (fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q from ⟨q, hqQ, rfl⟩)
      have hq_lt : ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) <
          sInf ((fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q) := by
        rw [hs]
        exact WithTop.coe_lt_coe.2 (hqmin.trans_le (min_le_left _ _))
      exact (not_lt_of_ge hle) hq_lt

/-- For a continuous path which starts below the level, the rational exit time is the infimum of all
times at which it exceeds the level. -/
lemma exitTimeRat_eq_sInf {w : ℝ≥0 → ℝ} (hw : Continuous w) {r : ℝ≥0}
    (hw0 : w 0 ≤ (r : ℝ)) :
    exitTimeRat r w =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (r : ℝ) < w t}) := by
  classical
  let A : Set ℝ≥0 := {t : ℝ≥0 | (r : ℝ) < w t}
  let Q : Set ℚ := {q : ℚ | 0 ≤ q ∧ (r : ℝ) < w (Real.toNNReal q)}
  change sInf ((fun q : ℚ ↦ ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0)) '' Q) =
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' A)
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    exact sInf_rat_image_le_of_continuous hw hw0 ht
  · apply le_sInf
    rintro _ ⟨q, hq, rfl⟩
    exact sInf_le (show ((Real.toNNReal q : ℝ≥0) : WithTop ℝ≥0) ∈
      (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' A from ⟨Real.toNNReal q, hq.2, rfl⟩)

/-- The first exit time of `(-∞, r]` is the infimum of the times at which the path exceeds `r`. -/
lemma firstExitTime_eq_sInf {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) :
    firstExitTime B (Set.Iic (r : ℝ)) ω =
      sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | (r : ℝ) < B t ω}) := by
  unfold firstExitTime debut
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by simpa using ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by simpa using ht, rfl⟩

end Kallenberg.Internal.LevyProcesses
