/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.LocalTime.RegenerativeEntryTimes
public import Kallenberg.Internal.JumpProcess.Points

/-! # Entry times of a set of times

Facts on one set `C` of times and its entry times `entryTime C r`, without probability. Most of them
suppose that `C` contains its limits from the right. The gaps of `C` are recovered from the entry
times after rational times (`entryGap`), and the entry times after rational times are dense in `C`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- `Kallenberg.Internal.Discounted.coe_untopD_of_lt_top` for an element that is not `⊤`, read from
right to left. -/
theorem eq_coe_untopD {x : WithTop ℝ≥0} (h : x ≠ ⊤) : x = ((x.untopD 0 : ℝ≥0) : WithTop ℝ≥0) :=
  (Internal.Discounted.coe_untopD_of_lt_top h.lt_top).symm

/-- The entry time after `r` is at least `r`. -/
theorem le_entryTime (C : Set ℝ≥0) (r : ℝ≥0) :
    (r : WithTop ℝ≥0) ≤ entryTime C r := by
  apply le_sInf
  rintro _ ⟨t, ⟨hrt, -⟩, rfl⟩
  exact WithTop.coe_le_coe.mpr hrt

/-- For a set that contains its limits from the right, the entry time after `r` is at most `r` iff
`r` is in the set. -/
theorem entryTime_le_self_iff {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (r : ℝ≥0) :
    entryTime C r ≤ (r : WithTop ℝ≥0) ↔ r ∈ C := by
  rw [entryTime_le_iff hC]
  constructor
  · rintro ⟨s, hs, hsC⟩
    rwa [← le_antisymm hs.2 hs.1]
  · exact fun h ↦ ⟨r, ⟨le_rfl, le_rfl⟩, h⟩

/-- A shift of a set that contains its limits from the right contains its limits from the right. -/
theorem rightClosed_add_shift {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (x : ℝ≥0) :
    ∀ t, (∃ᶠ s in 𝓝[>] t, x + s ∈ C) → x + t ∈ C := by
  intro t ht
  apply hC (x + t)
  rw [(nhdsGT_basis (x + t)).frequently_iff]
  intro u hxu
  have hxleu : x ≤ u := le_trans (le_add_right (a := x) (b := x) (c := t) le_rfl) hxu.le
  have htu : t < u - x := by
    rw [← NNReal.coe_lt_coe]
    rw [NNReal.coe_sub hxleu]
    have hxR : (x + t : ℝ) < (u : ℝ) := NNReal.coe_lt_coe.mpr hxu
    linarith
  rw [(nhdsGT_basis t).frequently_iff] at ht
  obtain ⟨s, hs, hsC⟩ := ht (u - x) htu
  refine ⟨x + s, ?_, hsC⟩
  constructor
  · simpa [add_comm] using add_lt_add_left hs.1 x
  · have hslt : s < u - x := hs.2
    have hcoes : ((u - x : ℝ≥0) : ℝ) = (u : ℝ) - (x : ℝ) := NNReal.coe_sub hxleu
    have hRs : (s : ℝ) < (u : ℝ) - (x : ℝ) := by
      have := NNReal.coe_lt_coe.mpr hslt
      rwa [hcoes] at this
    rw [← NNReal.coe_lt_coe, NNReal.coe_add]
    linarith

/-- A point of `C` that is isolated from the left is an entry time after a rational time. -/
theorem exists_rat_entryTime_eq_of_isolated_left {C : Set ℝ≥0} {u t : ℝ≥0} (htC : t ∈ C) (hut : u < t)
    (h : ∀ s ∈ Set.Ioo u t, s ∉ C) :
    ∃ q : ℚ, 0 ≤ q ∧ u < Real.toNNReal q ∧ Real.toNNReal q < t ∧
      entryTime C (Real.toNNReal q) = (t : WithTop ℝ≥0) := by
  obtain ⟨q, hq0, huq, hqt⟩ := (NNReal.lt_iff_exists_rat_btwn u t).mp hut
  refine ⟨q, hq0, huq, hqt, le_antisymm (sInf_le ⟨t, ⟨le_of_lt hqt, htC⟩, rfl⟩) (le_sInf ?_)⟩
  rintro _ ⟨s, ⟨hqs, hsC⟩, rfl⟩
  exact WithTop.coe_le_coe.2 (le_of_not_gt fun hst ↦ h s ⟨lt_of_lt_of_le huq hqs, hst⟩ hsC)

/-! ### The gaps -/

/-- The union of the gaps, as a function of the entry process. -/
def entryGap (x : ℝ≥0 → WithTop ℝ≥0) : Set ℝ≥0 :=
  ⋃ q : {q : ℚ // 0 ≤ q}, {s : ℝ≥0 | Real.toNNReal q.1 ≤ s ∧ (s : WithTop ℝ≥0) < x (Real.toNNReal q.1)}

private lemma entryGap_entryTime_subset_compl {C : Set ℝ≥0} : entryGap (entryTime C) ⊆ Cᶜ := by
  intro s hs
  simp only [entryGap, Set.mem_iUnion] at hs
  obtain ⟨q, hq1, hq2⟩ := hs
  intro hsC
  have hle : entryTime C (Real.toNNReal q.1) ≤ (s : WithTop ℝ≥0) := by
    apply sInf_le
    exact ⟨s, ⟨hq1, hsC⟩, rfl⟩
  exact (not_lt_of_ge hle) hq2

/-- The complement of a set that contains its limits from the right is the union of its gaps and of
a countable set. -/
private lemma exists_countable_compl_eq_entryGap_union {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) :
    ∃ D : Set ℝ≥0, D.Countable ∧ Cᶜ = entryGap (entryTime C) ∪ D ∧ Disjoint (entryGap (entryTime C)) D := by
  let D : Set ℝ≥0 := Cᶜ \ entryGap (entryTime C)
  refine ⟨D, ?_, ?_, ?_⟩
  · have hDclos : D ⊆ closure C := by
      intro s hsD
      by_contra hscl
      have hsC : s ∉ C := hsD.1
      have hs0 : 0 < s := by
        by_cases h0 : s = 0
        · exfalso
          subst s
          apply hsD.2
          simp only [entryGap, Set.mem_iUnion]
          refine ⟨⟨(0 : ℚ), le_rfl⟩, ?_⟩
          have hne : entryTime C 0 ≠ (0 : WithTop ℝ≥0) := by
            intro hzero
            exact hsC ((entryTime_mem_and_eq_self_iff hC 0).2.mp hzero)
          have hge := le_entryTime C 0
          have hgt : (0 : WithTop ℝ≥0) < entryTime C 0 := lt_of_le_of_ne hge (Ne.symm hne)
          simp only [Rat.cast_zero, Real.toNNReal_zero]
          exact ⟨le_rfl, hgt⟩
        · exact pos_iff_ne_zero.mpr h0
      have hopen : IsOpen (closure C)ᶜ := isClosed_closure.isOpen_compl
      have hmem : (closure C)ᶜ ∈ 𝓝 s := hopen.mem_nhds hscl
      obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hmem
      let δ : ℝ≥0 := Real.toNNReal ε
      have hδpos : 0 < δ := Real.toNNReal_pos.mpr hεpos
      have hδcoe : (δ : ℝ) = ε := Real.coe_toNNReal ε hεpos.le
      have hlt : max (0 : ℝ≥0) (s - δ) < s := max_lt hs0 (tsub_lt_self hs0 hδpos)
      obtain ⟨q, hq0, hqmax, hqlt⟩ :=
        (NNReal.lt_iff_exists_rat_btwn (max (0 : ℝ≥0) (s - δ)) s).mp hlt
      let r : ℝ≥0 := Real.toNNReal q
      have hrs : r < s := hqlt
      have hq_subset : Set.Icc r s ⊆ (closure C)ᶜ := by
        intro y hy
        have hsub_y : s - δ < y :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hqmax hy.1)
        have hcast : ((s - δ : ℝ≥0) : ℝ) < (y : ℝ) := NNReal.coe_lt_coe.mpr hsub_y
        have hy_le : (y : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hy.2
        have hy0 : (0 : ℝ) ≤ (y : ℝ) := NNReal.coe_nonneg y
        have hdist : dist y s < ε := by
          rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy_le), neg_sub]
          by_cases hδs : δ ≤ s
          · have hcast' : (s : ℝ) - ε < (y : ℝ) := by
              have htmp := hcast
              rw [NNReal.coe_sub hδs, hδcoe] at htmp
              exact htmp
            linarith
          · have hts : s < δ := not_le.mp hδs
            have htsR : (s : ℝ) < ε := by
              have htmp := NNReal.coe_lt_coe.mpr hts
              rwa [hδcoe] at htmp
            linarith
        exact hball (Metric.mem_ball.mpr hdist)
      have hnoC : ∀ y ∈ Set.Icc r s, y ∉ C := fun y hy hyC =>
        (hq_subset hy) (subset_closure hyC)
      have hnotle : ¬ entryTime C r ≤ (s : WithTop ℝ≥0) := by
        intro hle
        obtain ⟨y, hy, hyC⟩ := (entryTime_le_iff hC r s).mp hle
        exact hnoC y hy hyC
      have hgt : (s : WithTop ℝ≥0) < entryTime C r := lt_of_not_ge hnotle
      apply hsD.2
      simp only [entryGap, Set.mem_iUnion]
      exact ⟨⟨q, hq0⟩, hrs.le, hgt⟩
    have hDcount : D.Countable := by
      classical
      have hex : ∀ s : D, ∃ u : ℝ≥0, (s : ℝ≥0) < u ∧ ∀ v ∈ Set.Ioo (s : ℝ≥0) u, v ∉ C := by
        intro s
        have hnotfreq : ¬ ∃ᶠ u in 𝓝[>] (s : ℝ≥0), u ∈ C := fun hf => s.2.1 (hC s hf)
        have hev : ∀ᶠ u in 𝓝[>] (s : ℝ≥0), u ∉ C := Filter.not_frequently.mp hnotfreq
        rw [(nhdsGT_basis (s : ℝ≥0)).eventually_iff] at hev
        obtain ⟨u, hsu, hu⟩ := hev
        exact ⟨u, hsu, fun v hv => hu hv⟩
      let f : D → ℝ≥0 := fun s => Classical.choose (hex s)
      have hf_gt : ∀ s : D, (s : ℝ≥0) < f s := fun s => (Classical.choose_spec (hex s)).1
      have hf_disjC : ∀ s : D, ∀ v ∈ Set.Ioo (s : ℝ≥0) (f s), v ∉ C :=
        fun s => (Classical.choose_spec (hex s)).2
      have hpair : (Set.univ : Set D).PairwiseDisjoint (fun s : D => Set.Ioo (s : ℝ≥0) (f s)) := by
        intro s _ t _ hst
        change Disjoint (Set.Ioo (s : ℝ≥0) (f s)) (Set.Ioo (t : ℝ≥0) (f t))
        rw [Set.disjoint_left]
        intro v hvs hvt
        rcases lt_or_gt_of_ne hst with hstlt | htlt
        · have ht_in : (t : ℝ≥0) ∈ Set.Ioo (s : ℝ≥0) (f s) := ⟨hstlt, hvt.1.trans hvs.2⟩
          have htop : IsOpen (Set.Ioo (s : ℝ≥0) (f s)) := isOpen_Ioo
          have hsub : C ⊆ (Set.Ioo (s : ℝ≥0) (f s))ᶜ := by
            intro c hc hcin
            exact hf_disjC s c hcin hc
          have hclsub : closure C ⊆ (Set.Ioo (s : ℝ≥0) (f s))ᶜ :=
            closure_minimal hsub htop.isClosed_compl
          exact hclsub (hDclos t.2) ht_in
        · have hs_in : (s : ℝ≥0) ∈ Set.Ioo (t : ℝ≥0) (f t) := ⟨htlt, hvs.1.trans hvt.2⟩
          have htop : IsOpen (Set.Ioo (t : ℝ≥0) (f t)) := isOpen_Ioo
          have hsub : C ⊆ (Set.Ioo (t : ℝ≥0) (f t))ᶜ := by
            intro c hc hcin
            exact hf_disjC t c hcin hc
          have hclsub : closure C ⊆ (Set.Ioo (t : ℝ≥0) (f t))ᶜ :=
            closure_minimal hsub htop.isClosed_compl
          exact hclsub (hDclos s.2) hs_in
      have hcountD : (Set.univ : Set D).Countable :=
        Set.PairwiseDisjoint.countable_of_isOpen hpair
          (fun s _ => isOpen_Ioo)
          (fun s _ => Set.nonempty_Ioo.mpr (hf_gt s))
      have hCD : Countable D := Set.countable_univ_iff.mp hcountD
      exact Set.to_countable D
    exact hDcount
  · ext x
    constructor
    · intro hx
      by_cases hg : x ∈ entryGap (entryTime C)
      · exact Or.inl hg
      · exact Or.inr ⟨hx, hg⟩
    · rintro (hg | ⟨hx, -⟩)
      · exact entryGap_entryTime_subset_compl hg
      · exact hx
  · rw [Set.disjoint_left]
    intro x hxG hxD
    exact hxD.2 hxG

/-- Up to a null set, a set that contains its limits from the right is the complement of its gaps.
-/
theorem lebesgueNNReal_Iic_diff_entryGap {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (t : ℝ≥0) :
    lebesgueNNReal (Set.Iic t \ entryGap (entryTime C)) = lebesgueNNReal (C ∩ Set.Iic t) := by
  obtain ⟨D, hDc, hCeq, -⟩ := exists_countable_compl_eq_entryGap_union hC
  have hNS : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  have hnull : lebesgueNNReal D = 0 := hDc.measure_zero lebesgueNNReal
  apply le_antisymm
  · have hsub : Set.Iic t \ entryGap (entryTime C) ⊆ (C ∩ Set.Iic t) ∪ D := by
      rintro s ⟨hs, hsG⟩
      by_cases hsC : s ∈ C
      · exact Or.inl ⟨hsC, hs⟩
      · have hs' : s ∈ entryGap (entryTime C) ∪ D := hCeq ▸ hsC
        exact Or.inr (hs'.resolve_left hsG)
    calc lebesgueNNReal (Set.Iic t \ entryGap (entryTime C))
        ≤ lebesgueNNReal (C ∩ Set.Iic t) + lebesgueNNReal D :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = lebesgueNNReal (C ∩ Set.Iic t) := by rw [hnull, add_zero]
  · exact measure_mono fun s hs ↦ ⟨hs.2, fun hG ↦ entryGap_entryTime_subset_compl hG hs.1⟩

/-! ### Density of the entry times after rational times -/

/-- The finite entry times after rational times are dense in the closure of a set that contains `0`
and its limits from the right. -/
theorem closure_entryTime_rat_eq {C : Set ℝ≥0}
    (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (h0 : 0 ∈ C) :
    closure {x : ℝ≥0 | ∃ q : ℚ, 0 ≤ q ∧ entryTime C (Real.toNNReal q) = (x : WithTop ℝ≥0)} = closure C := by
  let S : Set ℝ≥0 := {x | ∃ q : ℚ, 0 ≤ q ∧ entryTime C (Real.toNNReal q) = (x : WithTop ℝ≥0)}
  have hSC : S ⊆ C := by
    rintro x ⟨q, _, hq⟩
    exact (entryTime_mem_and_eq_self_iff hC (Real.toNNReal q)).1 x hq
  have hCsub : C ⊆ closure S := by
    intro t ht
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ≥0 := Real.toNNReal ε
    have hδpos : 0 < δ := Real.toNNReal_pos.mpr hε
    have hδcoe : (δ : ℝ) = ε := Real.coe_toNNReal ε hε.le
    by_cases ht0 : t = 0
    · refine ⟨0, ?_, ?_⟩
      · refine ⟨(0 : ℚ), le_rfl, ?_⟩
        simpa using (entryTime_mem_and_eq_self_iff hC 0).2.mpr (ht0 ▸ h0)
      · rw [ht0, dist_self]
        exact hε
    · have htp : 0 < t := pos_iff_ne_zero.mpr ht0
      have hlt : max (0 : ℝ≥0) (t - δ) < t := max_lt htp (tsub_lt_self htp hδpos)
      obtain ⟨q, hq0, hqmax, hqlt⟩ :=
        (NNReal.lt_iff_exists_rat_btwn (max (0 : ℝ≥0) (t - δ)) t).mp hlt
      let r : ℝ≥0 := Real.toNNReal q
      have hrt : r < t := hqlt
      have hrgt : max (0 : ℝ≥0) (t - δ) < r := hqmax
      have hmem : ∃ s ∈ Set.Icc r t, s ∈ C := ⟨t, ⟨hrt.le, le_rfl⟩, ht⟩
      have hle : entryTime C r ≤ (t : WithTop ℝ≥0) := (entryTime_le_iff hC r t).2 hmem
      have hne : entryTime C r ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt (WithTop.coe_lt_top t)) hle
      obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hne
      have he_le : e ≤ t := WithTop.coe_le_coe.mp (he ▸ hle)
      have hre : r ≤ e := WithTop.coe_le_coe.mp (he ▸ le_entryTime C r)
      have hsub_e : t - δ < e := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hrgt hre)
      refine ⟨e, ?_, ?_⟩
      · exact ⟨q, hq0, he.symm⟩
      · rw [NNReal.dist_eq]
        have hetr : (e : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr he_le
        rw [abs_of_nonneg (sub_nonneg.mpr hetr)]
        have hcast : ((t - δ : ℝ≥0) : ℝ) < (e : ℝ) := NNReal.coe_lt_coe.mpr hsub_e
        by_cases hδt : δ ≤ t
        · rw [NNReal.coe_sub hδt, hδcoe] at hcast
          linarith
        · have htδ0 : t < δ := not_le.mp hδt
          have htz : t - δ = 0 := tsub_eq_zero_of_le htδ0.le
          rw [htz] at hcast
          simp only [NNReal.coe_zero] at hcast
          have htδ : (t : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr htδ0.le
          rw [hδcoe] at htδ
          linarith
  apply le_antisymm
  · exact closure_mono hSC
  · exact closure_minimal hCsub isClosed_closure

end Kallenberg.Internal.LocalTime
