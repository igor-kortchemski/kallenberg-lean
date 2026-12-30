/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Order.Compact
public import Kallenberg.LocalTime.DefinitionsExcursion

/-! # Auxiliary results: Open gaps and their endpoints

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- Used for [kallenberg2021], before Lemma 29.9: the right end of the gap after `s` is at most any
point of the closure of `C` strictly to the right of `s`. -/
theorem gapEnd_le_of_mem_closure {C : Set ℝ≥0} {s r : ℝ≥0}
    (hsr : s < r) (hr : r ∈ closure C) :
    gapEnd C s ≤ (r : ℝ≥0∞) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨v, hrv, hvg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hrv' : r < v := ENNReal.coe_lt_coe.mp hrv
  let ε : ℝ := min (((r : ℝ) - (s : ℝ)) / 2) (((v : ℝ) - (r : ℝ)) / 2)
  have hεpos : 0 < ε := by
    rw [lt_min_iff]
    constructor <;> linarith [NNReal.coe_lt_coe.mpr hsr, NNReal.coe_lt_coe.mpr hrv']
  obtain ⟨t, htC, hdist⟩ := Metric.mem_closure_iff.mp hr ε hεpos
  have hdist0 : |(r : ℝ) - (t : ℝ)| < ε := by
    simpa [NNReal.dist_eq] using hdist
  have hdist' : |(t : ℝ) - (r : ℝ)| < ε := by
    simpa [abs_sub_comm] using hdist0
  have hts : s < t := by
    rw [← NNReal.coe_lt_coe]
    have hε1 : ε ≤ (((r : ℝ) - (s : ℝ)) / 2) := min_le_left _ _
    have hle1 := abs_le.mp hdist'.le
    have hrst : (0 : ℝ) < (r : ℝ) - (s : ℝ) := by
      linarith [NNReal.coe_lt_coe.mpr hsr]
    linarith [hε1, hle1.1, hrst]
  have htv : t < v := by
    rw [← NNReal.coe_lt_coe]
    have hε2 : ε ≤ (((v : ℝ) - (r : ℝ)) / 2) := min_le_right _ _
    have hle1 := abs_le.mp hdist'.le
    have hrvt : (0 : ℝ) < (v : ℝ) - (r : ℝ) := by
      linarith [NNReal.coe_lt_coe.mpr hrv']
    linarith [hε2, hle1.2, hrvt]
  have hmem : (t : ℝ≥0∞) ∈ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t | s < t ∧ t ∈ C} :=
    ⟨t, ⟨hts, htC⟩, rfl⟩
  have ht_le : gapEnd C s ≤ (t : ℝ≥0∞) := sInf_le hmem
  have htvE : (t : ℝ≥0∞) < (v : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr htv
  exact (not_lt_of_ge ht_le) (lt_trans htvE hvg)

/-- Used for [kallenberg2021], before Lemma 29.9: for any set `C` of times, the left ends of its
gaps are countable. -/
theorem countable_gapStarts (C : Set ℝ≥0) : (gapStarts C).Countable := by
  classical
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hex : ∀ s : gapStarts C, ∃ n : ℕ, s.1 < q n ∧ (q n : ℝ≥0∞) < gapEnd C s.1 := by
    intro s
    obtain ⟨v, hsv, hvg⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp s.2.2
    have hsv' : s.1 < v := ENNReal.coe_lt_coe.mp hsv
    obtain ⟨n, hn⟩ := hq.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hsv')
    refine ⟨n, hn.1, ?_⟩
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hn.2) hvg.le
  let idx : gapStarts C → ℕ := fun s ↦ Nat.find (hex s)
  have hidx_spec : ∀ s : gapStarts C, s.1 < q (idx s) ∧
      (q (idx s) : ℝ≥0∞) < gapEnd C s.1 := fun s ↦ Nat.find_spec (hex s)
  have hinj : Function.Injective idx := by
    intro s s' hss'
    apply Subtype.ext
    by_contra hsne
    have hs := hidx_spec s
    have hs' := hidx_spec s'
    rw [← hss'] at hs'
    rcases lt_or_gt_of_ne hsne with hlt | hlt
    · have hle := gapEnd_le_of_mem_closure hlt s'.2.1
      have hlt' : (s' : ℝ≥0∞) < gapEnd C s.1 :=
        lt_trans (ENNReal.coe_lt_coe.mpr hs'.1) hs.2
      exact (not_lt_of_ge hle) hlt'
    · have hle := gapEnd_le_of_mem_closure hlt s.2.1
      have hlt' : (s : ℝ≥0∞) < gapEnd C s'.1 :=
        lt_trans (ENNReal.coe_lt_coe.mpr hs.1) hs'.2
      exact (not_lt_of_ge hle) hlt'
  exact Set.countable_iff_exists_injective.mpr ⟨idx, hinj⟩

/-- Check of `gapEnd`: there is at most one gap of infinite length, and it is the last gap. -/
theorem le_of_gapEnd_eq_top {C : Set ℝ≥0} {s : ℝ≥0} (hs : gapEnd C s = ⊤) :
    ∀ s' ∈ gapStarts C, s' ≤ s := by
  intro s' hs'
  by_contra hle
  rw [not_le] at hle
  have hle_end := gapEnd_le_of_mem_closure hle hs'.1
  rw [hs] at hle_end
  exact (not_le_of_gt (ENNReal.coe_lt_top (r := s'))) hle_end

/-- The finite right endpoint of a gap is in the closure of the set of times. -/
private lemma gapEnd_mem_closure {C : Set ℝ≥0} {s : ℝ≥0} :
    ∀ t : ℝ≥0, gapEnd C s = t → t ∈ closure C := by
  intro t hgt
  rw [Metric.mem_closure_iff]
  intro ε hεpos
  let δ : ℝ≥0 := Real.toNNReal (ε / 2)
  have hδpos : 0 < δ := Real.toNNReal_pos.mpr (half_pos hεpos)
  have hδlt : (δ : ℝ) < ε := by
    rw [Real.coe_toNNReal _ (half_pos hεpos).le]
    linarith
  have hlt : gapEnd C s < ((t + δ : ℝ≥0) : ℝ≥0∞) := by
    rw [hgt]
    exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t hδpos)
  obtain ⟨x, hxmem, hxlt⟩ := (sInf_lt_iff).mp (by simpa [gapEnd] using hlt)
  obtain ⟨b, ⟨hsb, hbC⟩, rfl⟩ := hxmem
  have htb : (t : ℝ≥0∞) ≤ (b : ℝ≥0∞) := by
    rw [← hgt, gapEnd]
    exact sInf_le ⟨b, ⟨hsb, hbC⟩, rfl⟩
  have htb' : t ≤ b := ENNReal.coe_le_coe.mp htb
  have hbe : b < t + δ := ENNReal.coe_lt_coe.mp hxlt
  refine ⟨b, hbC, ?_⟩
  rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr htb'))]
  have hbtrlt : (b : ℝ) < (t : ℝ) + (δ : ℝ) := by
    simpa [NNReal.coe_add] using (NNReal.coe_lt_coe.mpr hbe)
  linarith

/-- Check of `gapStarts` and `gapEnd`: if `0` is in the closure of `C`, the complement of the
closure is the disjoint union of the gaps `(s, gapEnd C s)`, and the right end of a gap, if it is
finite, is in the closure. So the gaps are the components of the complement. -/
theorem compl_closure_eq_iUnion_gaps {C : Set ℝ≥0} (h0 : 0 ∈ closure C) :
    (closure C)ᶜ = ⋃ s ∈ gapStarts C, {r : ℝ≥0 | s < r ∧ (r : ℝ≥0∞) < gapEnd C s} ∧
      (gapStarts C).PairwiseDisjoint (fun s ↦ {r : ℝ≥0 | s < r ∧ (r : ℝ≥0∞) < gapEnd C s}) ∧
      ∀ s ∈ gapStarts C, ∀ t : ℝ≥0, gapEnd C s = t → t ∈ closure C := by
  constructor
  · ext r
    constructor
    · intro hr
      rw [Set.mem_compl_iff] at hr
      let K : Set ℝ≥0 := closure C ∩ Set.Iic r
      have hKsub : K ⊆ Set.Icc 0 r := fun x hx ↦ ⟨bot_le, hx.2⟩
      have hKclosed : IsClosed K := isClosed_closure.inter isClosed_Iic
      have hKcompact : IsCompact K :=
        IsCompact.of_isClosed_subset isCompact_Icc hKclosed hKsub
      have hKne : K.Nonempty := ⟨0, by simp [K, h0]⟩
      obtain ⟨s, hsK, hsmax⟩ :=
        hKcompact.exists_isMaxOn hKne (continuous_id.continuousOn (s := K))
      have hscl : s ∈ closure C := hsK.1
      have hsrle : s ≤ r := hsK.2
      have hsr : s < r := lt_of_le_of_ne hsrle fun h ↦ hr (h ▸ hscl)
      obtain ⟨a, hsa, har⟩ := exists_between hsr
      have hss : (s : ℝ≥0∞) < gapEnd C s := by
        have hbound : ∀ x ∈ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t | s < t ∧ t ∈ C},
            (a : ℝ≥0∞) ≤ x := by
          rintro _ ⟨t, ⟨hst, htC⟩, rfl⟩
          have hta : a < t := by
            by_contra hta
            have htle : t ≤ a := le_of_not_gt hta
            have htK : t ∈ K := ⟨subset_closure htC, le_trans htle (le_of_lt har)⟩
            exact (not_lt_of_ge (hsmax htK)) hst
          exact ENNReal.coe_le_coe.mpr hta.le
        have ha_le : (a : ℝ≥0∞) ≤ gapEnd C s := le_sInf hbound
        exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hsa) ha_le
      have hs_mem : s ∈ gapStarts C := ⟨hscl, hss⟩
      have hnotmem : ¬ ∀ ε : ℝ, 0 < ε → ∃ b ∈ C, dist r b < ε := by
        intro h
        exact hr (Metric.mem_closure_iff.mpr h)
      push Not at hnotmem
      obtain ⟨δ, hδpos, hδC⟩ := hnotmem
      let e : ℝ≥0 := Real.toNNReal (δ / 2)
      have hepos : 0 < e := Real.toNNReal_pos.mpr (by linarith)
      have heδ : (e : ℝ) < δ := by
        rw [Real.coe_toNNReal _ (by linarith)]
        linarith
      let w : ℝ≥0 := r + e
      have hrw : r < w := lt_add_of_pos_right r hepos
      have hw_bound : ∀ x ∈ (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t | s < t ∧ t ∈ C},
          (w : ℝ≥0∞) ≤ x := by
        rintro _ ⟨t, ⟨hst, htC⟩, rfl⟩
        have hrt : r < t := by
          by_contra hrt
          have htrle : t ≤ r := le_of_not_gt hrt
          have htK : t ∈ K := ⟨subset_closure htC, htrle⟩
          exact (not_lt_of_ge (hsmax htK)) hst
        have hδt : δ ≤ dist r t := hδC t htC
        have hwt : w ≤ t := by
          rw [← NNReal.coe_le_coe]
          have hdist : dist r t = (t : ℝ) - (r : ℝ) := by
            have hle_rt : (r : ℝ) - (t : ℝ) ≤ 0 :=
              sub_nonpos.mpr (NNReal.coe_le_coe.mpr hrt.le)
            rw [NNReal.dist_eq, abs_of_nonpos hle_rt]
            ring
          rw [hdist] at hδt
          dsimp [w]
          linarith [heδ, hδt]
        exact ENNReal.coe_le_coe.mpr hwt
      have hr_lt_gap : (r : ℝ≥0∞) < gapEnd C s := by
        have hw_le : (w : ℝ≥0∞) ≤ gapEnd C s := le_sInf hw_bound
        exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hrw) hw_le
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨s, hs_mem, hsr, hr_lt_gap⟩
    · intro hr
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hr
      rcases hr with ⟨s, hs_mem, hsr, hr_gap⟩
      intro hrcl
      exact (not_lt_of_ge (gapEnd_le_of_mem_closure hsr hrcl)) hr_gap
  · constructor
    · intro s hs s' hs' hne
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro r h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      rcases h1 with ⟨hsr, hrgap⟩
      rcases h2 with ⟨hs'r, hrgap'⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle := gapEnd_le_of_mem_closure hlt hs'.1
        have hlt' : (s' : ℝ≥0∞) < gapEnd C s :=
          lt_trans (ENNReal.coe_lt_coe.mpr hs'r) hrgap
        exact (not_lt_of_ge hle) hlt'
      · have hle := gapEnd_le_of_mem_closure hlt hs.1
        have hlt' : (s : ℝ≥0∞) < gapEnd C s' :=
          lt_trans (ENNReal.coe_lt_coe.mpr hsr) hrgap'
        exact (not_lt_of_ge hle) hlt'
    · intro s _ t hgt
      exact gapEnd_mem_closure t hgt

end Kallenberg.Internal.LocalTime
