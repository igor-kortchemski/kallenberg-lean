/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.MatchRows
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.Internal.LocalTime.PoissonCounts
public import Kallenberg.Internal.LocalTime.VisitRestart
public import Kallenberg.Internal.LocalTime.GapObservations
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.LocalTime.MarkTests
public import Kallenberg.Internal.BrownianCalculus.TerminalCompensator
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.MonotoneContinuity

/-! # Auxiliary results: Continuous cut and adapted recovery

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`.

The method: the Poisson levels matched with the gaps of the visit set give a path, the supremum of
the levels of the gaps completed by the time `t`. Its range is dense, so that it is continuous. By
the law of large numbers for Poisson counts, it is the limit of the normalized numbers of long
excursions completed by the time `t`; this limit is a function of the path only, hence it is
adapted, and it is additive under the shifts at the visits. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### Gaps of a nowhere dense set of times -/

section Gaps

variable {C : Set ℝ≥0}

/-- Between two points of the closure of a nowhere dense set there is a gap. -/
private lemma exists_gap_between (h0 : 0 ∈ C) (hd : IsNowhereDense C) {p q : ℝ≥0} (hpq : p < q) (hp : p ∈ closure C)
    (hq : q ∈ closure C) : ∃ s ∈ gapStarts C, p ≤ s ∧ s < q ∧ gapEnd C s ≤ q := by
  obtain ⟨r, hr, hrC⟩ : ∃ r ∈ Set.Ioo p q, r ∉ closure C := by
    by_contra hcon
    push Not at hcon
    have h1 : Set.Ioo p q ⊆ interior (closure C) := interior_maximal hcon isOpen_Ioo
    rw [show interior (closure C) = ∅ from hd] at h1
    exact (Set.nonempty_Ioo.2 hpq).not_subset_empty h1
  have h2 : r ∈ (closure C)ᶜ := hrC
  rw [(compl_closure_eq_iUnion_gaps (subset_closure h0)).1] at h2
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h2
  obtain ⟨s, hs, hsr, hrs⟩ := h2
  refine ⟨s, hs, ?_, hsr.trans hr.2, gapEnd_le_of_mem_closure (hsr.trans hr.2) hq⟩
  by_contra hsp
  exact (ENNReal.coe_le_coe.1 (hrs.le.trans (gapEnd_le_of_mem_closure (not_le.1 hsp) hp))).not_gt hr.1

/-- If a nowhere dense set of times has no infinite gap, there are gaps after every time. -/
private lemma exists_gap_after (h0 : 0 ∈ C) (hd : IsNowhereDense C) (hfin : ∀ s ∈ gapStarts C, gapEnd C s ≠ ⊤) (t : ℝ≥0) :
    ∃ s ∈ gapStarts C, t ≤ s := by
  have key : ∀ t : ℝ≥0, ∃ q ∈ closure C, t < q := by
    intro t
    by_cases ht : t + 1 ∈ closure C
    · exact ⟨t + 1, ht, lt_add_of_pos_right t one_pos⟩
    · have h2 : t + 1 ∈ (closure C)ᶜ := ht
      rw [(compl_closure_eq_iUnion_gaps (subset_closure h0)).1] at h2
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h2
      obtain ⟨s, hs, -, hrs⟩ := h2
      have h3 := (ENNReal.coe_toNNReal (hfin s hs)).symm
      refine ⟨(gapEnd C s).toNNReal, (compl_closure_eq_iUnion_gaps (subset_closure h0)).2.2 s hs _ h3, ?_⟩
      rw [h3] at hrs
      exact (lt_add_of_pos_right t one_pos).trans (ENNReal.coe_lt_coe.1 hrs)
  obtain ⟨p, hp, htp⟩ := key t
  obtain ⟨q, hq, hpq⟩ := key p
  obtain ⟨s, hs, hps, -⟩ := exists_gap_between h0 hd hpq hp hq
  exact ⟨s, hs, htp.le.trans hps⟩

/-- Every neighborhood of a point of a perfect set of times contains three successive points of the
set. -/
private lemma exists_three_points {D : Set ℝ≥0} (hD : Perfect D) {q : ℝ≥0} (hq : q ∈ D) {U : Set ℝ≥0} (hU : U ∈ 𝓝 q) :
    ∃ u ∈ U ∩ D, ∃ v ∈ U ∩ D, ∃ w ∈ U ∩ D, u < v ∧ v < w := by
  have hacc := accPt_iff_nhds.1 (hD.acc q hq)
  have hqU : q ∈ U ∩ D := ⟨mem_of_mem_nhds hU, hq⟩
  obtain ⟨y, hy, hyq⟩ := hacc U hU
  obtain ⟨z, hz, hzq⟩ := hacc (U ∩ {y}ᶜ) (inter_mem hU (isOpen_compl_singleton.mem_nhds (Ne.symm hyq)))
  have hzy : z ≠ y := hz.1.2
  have hz' : z ∈ U ∩ D := ⟨hz.1.1, hz.2⟩
  rcases lt_or_gt_of_ne hyq with h1 | h1 <;> rcases lt_or_gt_of_ne hzq with h2 | h2 <;> rcases lt_or_gt_of_ne hzy with h3 | h3
  · exact ⟨z, hz', y, hy, q, hqU, h3, h1⟩
  · exact ⟨y, hy, z, hz', q, hqU, h3, h2⟩
  · exact absurd (h2.trans (h3.trans h1)) (lt_irrefl _)
  · exact ⟨y, hy, q, hqU, z, hz', h1, h2⟩
  · exact ⟨z, hz', q, hqU, y, hy, h2, h1⟩
  · exact absurd (h1.trans (h3.trans h2)) (lt_irrefl _)
  · exact ⟨q, hqU, z, hz', y, hy, h2, h3⟩
  · exact ⟨q, hqU, y, hy, z, hz', h1, h3⟩

end Gaps

/-! ### The continuous cut -/

section Cut

variable {C : Set ℝ≥0} {f : ℝ≥0 → ℝ≥0} {K : ℝ≥0∞}

/-- The supremum of the levels `f s` of the gaps with left end `s` that are completed by the time
`t`. -/
private noncomputable def cut (C : Set ℝ≥0) (f : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ s ∈ {s ∈ gapStarts C | gapEnd C s ≤ t}, (f s : ℝ≥0∞)

/-- The cut is nondecreasing. -/
private lemma cut_mono : Monotone (cut C f) := fun _ _ h ↦
  biSup_mono fun _ hs ↦ ⟨hs.1, hs.2.trans (ENNReal.coe_le_coe.2 h)⟩

/-- On a gap, its left end included, the cut is equal to the level of the gap. -/
private lemma cut_eq (hf : StrictMonoOn f (gapStarts C)) (hK : ∀ s ∈ gapStarts C, (f s : ℝ≥0∞) ≤ K)
    (hdense : ∀ r t : ℝ≥0, r < t → (t : ℝ≥0∞) < K → ∃ s ∈ gapStarts C, r < f s ∧ f s < t) {s t : ℝ≥0} (hs : s ∈ gapStarts C)
    (hst : s ≤ t) (ht : (t : ℝ≥0∞) < gapEnd C s) : cut C f t = f s := by
  apply le_antisymm
  · refine iSup₂_le fun r hr ↦ ENNReal.coe_le_coe.2 (hf.monotoneOn hr.1 hs ?_)
    by_contra hsr
    have h1 := gapEnd_le_of_mem_closure (not_le.1 hsr) hr.1.1
    exact (h1.trans_lt (hr.1.2.trans_le hr.2)).not_ge ht.le
  · refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨r, hcr, hrs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    obtain ⟨t', hrt', hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrs
    obtain ⟨s', hs', h1, h2⟩ := hdense r t' (ENNReal.coe_lt_coe.1 hrt') (hts.trans_le (hK s hs))
    have h3 : s' < s := (hf.lt_iff_lt hs' hs).1 (h2.trans (ENNReal.coe_lt_coe.1 hts))
    have h4 : (f s' : ℝ≥0∞) ≤ cut C f t :=
      le_iSup₂ (f := fun s (_ : s ∈ {s ∈ gapStarts C | gapEnd C s ≤ t}) ↦ (f s : ℝ≥0∞)) s'
        ⟨hs', (gapEnd_le_of_mem_closure h3 hs.1).trans (ENNReal.coe_le_coe.2 hst)⟩
    exact (hcr.trans (ENNReal.coe_lt_coe.2 h1)).trans_le h4

/-- The levels of the gaps of a perfect nowhere dense closed set of times extend to a continuous
nondecreasing path that is supported by this set. -/
private lemma exists_clock (h0 : 0 ∈ C) (hp : Perfect (closure C)) (hd : IsNowhereDense C) (hf : StrictMonoOn f (gapStarts C))
    (hlev : ∀ s ∈ gapStarts C, 0 < f s ∧ (f s : ℝ≥0∞) ≤ K ∧ ((f s : ℝ≥0∞) = K ↔ gapEnd C s = ⊤))
    (hdense : ∀ r t : ℝ≥0, r < t → (t : ℝ≥0∞) < K → ∃ s ∈ gapStarts C, r < f s ∧ f s < t) :
    ∃ l : ℝ≥0 → ℝ, l 0 = 0 ∧ Monotone l ∧ Continuous l ∧ (pathMeasure l).support = closure C ∧
      (⨆ r, ENNReal.ofReal (l r)) = K ∧ ∀ s ∈ gapStarts C, l s = f s := by
  have hK : ∀ s ∈ gapStarts C, (f s : ℝ≥0∞) ≤ K := fun s hs ↦ (hlev s hs).2.1
  have hcut : ∀ {s t : ℝ≥0}, s ∈ gapStarts C → s ≤ t → (t : ℝ≥0∞) < gapEnd C s → cut C f t = f s := fun hs hst ht ↦
    cut_eq hf hK hdense hs hst ht
  have hcutK : ∀ t, cut C f t ≤ K := fun t ↦ iSup₂_le fun s hs ↦ hK s hs.1
  have hzero : cut C f 0 = 0 := by
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) bot_le
    exact absurd (hs.1.2.trans_le hs.2) (by simp)
  have hfin : ∀ t, cut C f t ≠ ⊤ := by
    intro t
    by_cases hKtop : K = ⊤
    · obtain ⟨s, hs, hts⟩ := exists_gap_after h0 hd (fun s hs h ↦ ENNReal.coe_ne_top (((hlev s hs).2.2.2 h).trans hKtop)) t
      refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := f s)) ?_
      rw [← hcut hs le_rfl hs.2]
      exact cut_mono hts
    · exact ne_top_of_le_ne_top hKtop (hcutK t)
  have hcont : Continuous (cut C f) := by
    let F : ℝ≥0 → Set.Iic K := fun t ↦ ⟨cut C f t, hcutK t⟩
    have hFmono : Monotone F := fun _ _ h ↦ cut_mono h
    have hrange : DenseRange F := by
      by_cases hK0 : K = 0
      · intro y
        have hy : y = F 0 := Subtype.ext ((le_antisymm (y.2.trans_eq hK0) bot_le).trans hzero.symm)
        rw [hy]
        exact subset_closure ⟨0, rfl⟩
      · have : Nontrivial (Set.Iic K) := ⟨⟨⟨0, Set.mem_Iic.2 bot_le⟩,⟨K, Set.mem_Iic.2 le_rfl⟩, fun h ↦ hK0 (congrArg Subtype.val h).symm⟩⟩
        refine dense_of_exists_between fun p q hpq ↦ ?_
        have hpq' : (p : ℝ≥0∞) < q := hpq
        obtain ⟨r, hpr, hrq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpq'
        obtain ⟨t, hrt, htq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrq
        obtain ⟨s, hs, h1, h2⟩ := hdense r t (ENNReal.coe_lt_coe.1 hrt) (htq.trans_le q.2)
        have h3 : (F s : ℝ≥0∞) = f s := hcut hs le_rfl hs.2
        refine ⟨F s, ⟨s, rfl⟩, ?_, ?_⟩
        · change (p : ℝ≥0∞) < (F s : ℝ≥0∞)
          rw [h3]
          exact hpr.trans (ENNReal.coe_lt_coe.2 h1)
        · change (F s : ℝ≥0∞) < (q : ℝ≥0∞)
          rw [h3]
          exact (ENNReal.coe_lt_coe.2 h2).trans htq
    exact continuous_subtype_val.comp (hFmono.continuous_of_denseRange hrange)
  let l : ℝ≥0 → ℝ := fun t ↦ (cut C f t).toReal
  have hlmono : Monotone l := fun _ _ h ↦ ENNReal.toReal_mono (hfin _) (cut_mono h)
  have hlcont : Continuous l := continuous_iff_continuousAt.2 fun t ↦
    (ENNReal.tendsto_toReal (hfin t)).comp hcont.continuousAt
  have hls : ∀ {s t : ℝ≥0}, s ∈ gapStarts C → s ≤ t → (t : ℝ≥0∞) < gapEnd C s → l t = f s := by
    intro s t hs hst ht
    change (cut C f t).toReal = f s
    rw [hcut hs hst ht, ENNReal.coe_toReal]
  refine ⟨l, ?_, hlmono, hlcont, ?_, ?_, fun s hs ↦ hls hs le_rfl hs.2⟩
  · change (cut C f 0).toReal = 0
    rw [hzero, ENNReal.toReal_zero]
  · ext q
    constructor
    · intro hq
      by_contra hqC
      have h2 : q ∈ (closure C)ᶜ := hqC
      rw [(compl_closure_eq_iUnion_gaps (subset_closure h0)).1] at h2
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h2
      obtain ⟨s, hs, hsq, hqs⟩ := h2
      obtain ⟨v, hqv, hvs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hqs
      have hqv' := ENNReal.coe_lt_coe.1 hqv
      have h3 := (Measure.mem_support_iff_forall q).1 hq (Set.Ioo s v) (isOpen_Ioo.mem_nhds ⟨hsq, hqv'⟩)
      have h4 : pathMeasure l (Set.Ioc s v) = 0 := by
        rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc hlmono hlcont.isRightContinuous, hls hs (hsq.trans hqv').le hvs,
          hls hs le_rfl hs.2, sub_self, ENNReal.ofReal_zero]
      exact h3.ne' (measure_mono_null Set.Ioo_subset_Ioc_self h4)
    · intro hq
      refine (Measure.mem_support_iff_forall q).2 fun U hU ↦ ?_
      obtain ⟨b, c, -, hbc, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hU
      obtain ⟨p, hp1, v, hv, w, hw, hpv, hvw⟩ := exists_three_points hp hq hbc
      obtain ⟨s, hs, hps, hsv, -⟩ := exists_gap_between h0 hd hpv hp1.2 hv.2
      obtain ⟨r, hr, hvr, hrw, -⟩ := exists_gap_between h0 hd hvw hv.2 hw.2
      have h1 : Set.Ioc s r ⊆ U := fun z hz ↦
        hsub ⟨hp1.1.1.trans (hps.trans hz.1.le), hz.2.trans (hrw.le.trans hw.1.2)⟩
      refine lt_of_lt_of_le ?_ (measure_mono h1)
      rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc hlmono hlcont.isRightContinuous, hls hs le_rfl hs.2, hls hr le_rfl hr.2,
        ENNReal.ofReal_pos, sub_pos]
      exact NNReal.coe_lt_coe.2 (hf hs hr (hsv.trans_le hvr))
  · have h1 : ∀ r, ENNReal.ofReal (l r) = cut C f r := fun r ↦ ENNReal.ofReal_toReal (hfin r)
    simp_rw [h1]
    refine le_antisymm (iSup_le hcutK) (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨r, hcr, hrK⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    obtain ⟨t, hrt, htK⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrK
    obtain ⟨s, hs, h2, -⟩ := hdense r t (ENNReal.coe_lt_coe.1 hrt) htK
    refine (hcr.trans (ENNReal.coe_lt_coe.2 h2)).trans_le ?_
    rw [← hcut hs le_rfl hs.2]
    exact le_iSup (cut C f) s

end Cut

/-- If a point measure is matched with the excursions of a path from `a`, with a visit set that is
nowhere dense and has a perfect closure, then the matched levels are the values at the left ends of
the gaps of a continuous nondecreasing path, supported by the closure of the visit set. -/
theorem DenseClock.exists_path_of_matched {S : Type v} [TopologicalSpace S] [MeasurableSpace S] {a : S} {x : CadlagPath S}
    {μ : Measure (ℝ≥0 × CadlagPath S)} (h : MatchRows.Matched a x μ) (h0 : x.1 0 = a) (hp : Perfect (closure (x.timesAt a)))
    (hd : IsNowhereDense (x.timesAt a)) :
    ∃ l : ℝ≥0 → ℝ, l 0 = 0 ∧ Monotone l ∧ Continuous l ∧ (pathMeasure l).support = closure (x.timesAt a) ∧
      μ.restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r)} ×ˢ Set.univ) = x.excursionPointMeasure a l := by
  obtain ⟨K, f, hf, hlev, -, hdense, hμ⟩ := h
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := exists_clock (C := x.timesAt a) h0 hp hd hf hlev hdense
  refine ⟨l, h1, h2, h3, h4, ?_⟩
  rw [h5, hμ]
  unfold CadlagPath.excursionPointMeasure
  congr 1
  funext s
  rw [h6 s.1 s.2]

/-! ### Normalized counts of completed excursions -/

section Counts

variable {S : Type v} [TopologicalSpace S]

/-- The upper limit of the numbers of excursions longer than `b n` completed by the time `t`,
divided by `c n`. -/
private noncomputable def countClock (a : S) (b : ℕ → ℝ≥0) (c : ℕ → ℝ≥0∞) (t : ℝ≥0) (x : CadlagPath S) : ℝ :=
  (limsup (fun n ↦ (x.excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / c n) atTop).toReal

/-- If the normalized counts converge, the clock is their limit. -/
private lemma countClock_eq {a : S} {b : ℕ → ℝ≥0} {c : ℕ → ℝ≥0∞} {t : ℝ≥0} {x : CadlagPath S} {r : ℝ} (hr : 0 ≤ r)
    (h : Tendsto (fun n ↦ (x.excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / c n) atTop (𝓝 (ENNReal.ofReal r))) :
    countClock a b c t x = r := by
  unfold countClock
  rw [h.limsup_eq, ENNReal.toReal_ofReal hr]

/-- If the normalized counts converge to a nondecreasing path, the clock is additive under the shift
at a visit. -/
private lemma countClock_shift {a : S} {b : ℕ → ℝ≥0} {c : ℕ → ℝ≥0∞} {x : CadlagPath S} {l : ℝ≥0 → ℝ} (hl0 : l 0 = 0) (hl : Monotone l)
    (h : ∀ t : ℝ≥0, Tendsto (fun n ↦ (x.excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / c n) atTop (𝓝 (ENNReal.ofReal (l t))))
    {s : ℝ≥0} (hs : x.1 s = a) (t : ℝ≥0) : countClock a b c t (x.shift s) = l (s + t) - l s := by
  have hnn : 0 ≤ l s := hl0 ▸ hl (bot_le : 0 ≤ s)
  refine countClock_eq (sub_nonneg.2 (hl le_self_add)) ?_
  rw [ENNReal.ofReal_sub _ hnn]
  refine (ENNReal.Tendsto.sub (h (s + t)) (h s) (Or.inl ENNReal.ofReal_ne_top)).congr' ?_
  filter_upwards [(h s).eventually_lt_const ENNReal.ofReal_lt_top] with n hn
  have h1 := (shift_gaps hs).2.2.2 t (longExcursions a (b n))
  rw [ENNReal.coe_add, h1, ENat.toENNReal_add, ENNReal.add_div, ENNReal.add_sub_cancel_left hn.ne]

end Counts

/-- For an excursion law of infinite mass, there are positive lengths `b n` such that the excursions
longer than `b n` have a finite mass, at least `n ^ 2`. -/
private lemma exists_lengths {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [TopologicalSpace S] [MeasurableSpace S]
    {a : S} {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) (hi : ν Set.univ = ∞) :
    ∃ b : ℕ → ℝ≥0, ∀ n : ℕ, ν (longExcursions a (b n)) ≠ ∞ ∧ (n : ℝ≥0∞) ^ 2 ≤ ν (longExcursions a (b n)) := by
  have hcrit : 0 < criticalExcursionLength a X P := by
    refine pos_iff_ne_zero.2 fun h ↦ ?_
    rw [eq_zero_of_criticalExcursionLength_eq_zero hν h] at hi
    simp at hi
  obtain ⟨k, hk0, hk⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcrit
  have htop : ν (excursionPaths a) = ∞ := by
    have h1 := measure_univ_le_add_compl (μ := ν) (excursionPaths a)
    rwa [hi, hν.measure_compl, add_zero, top_le_iff] at h1
  have hlim := tendsto_measure_longExcursions_nhdsGT_zero a ν
  rw [htop] at hlim
  have hex : ∀ n : ℕ, ∃ h : ℝ≥0, ν (longExcursions a h) ≠ ∞ ∧ (n : ℝ≥0∞) ^ 2 ≤ ν (longExcursions a h) := by
    intro n
    have h1 := hlim.eventually_const_lt (show (n : ℝ≥0∞) ^ 2 < ∞ from ENNReal.pow_lt_top (ENNReal.natCast_lt_top n))
    have h2 : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, h ∈ Set.Ioo 0 k := Ioo_mem_nhdsGT (ENNReal.coe_lt_coe.1 hk0)
    obtain ⟨h, h3, h4⟩ := (h1.and h2).exists
    exact ⟨h, hν.measure_ne_top h h4.1 ((ENNReal.coe_lt_coe.2 h4.2).trans hk), h3.le⟩
  choose b hb using hex
  exact ⟨b, hb⟩

/-- Let `X` start at `a` and be regenerative at `a`, with an excursion law `ν` of infinite mass, and
let the visit set of `a` be almost surely nowhere dense with a perfect closure. Then there is an
adapted continuous clock `L`, additive under the shifts at the visits of `a`, whose support is the
closure of the visit set, and for which an excursion point process with intensity `λ ⊗ ν` exists on
an extension of the probability space. -/
theorem DenseClock.exists_dense {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}
    {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)} (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) (hi : ν Set.univ = ∞)
    (hperf : ∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt a))) (hd : ∀ᵐ ω ∂P, IsNowhereDense ((X ω).timesAt a)) :
    ∃ L : ℝ≥0 → Ω → ℝ, ShiftClock 𝓕 P a X L ∧ (∀ᵐ ω ∂P, (pathMeasure (L · ω)).support = closure ((X ω).timesAt a)) ∧
      (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)),
        IsExcursionPointProcess a X ν L P π ξ P') := by
  have hsf : SigmaFinite ν := isExcursionLaw_sigmaFinite hν
  have hstd : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have hXm : Measurable X := measurable_path hX.adapted
  obtain ⟨ξ, hξ, hmatch⟩ := MatchRows.exists_matched h𝓕 hX h0 hν hi
  obtain ⟨b, hb⟩ := exists_lengths hν hi
  let c : ℕ → ℝ≥0∞ := fun n ↦ ν (longExcursions a (b n))
  let f : ℝ≥0 → CadlagPath S → ℝ := countClock a b c
  have hfst : MeasurePreserving (Prod.fst : Ω × unitInterval → Ω) (P.prod volume) P := measurePreserving_fst
  -- on the extension, the clock is the cut
  have hup : ∀ᵐ z ∂P.prod (volume : Measure unitInterval), ((f 0 (X z.1) = 0 ∧ Monotone (f · (X z.1)) ∧ Continuous (f · (X z.1)) ∧
      (pathMeasure (f · (X z.1))).support = closure ((X z.1).timesAt a)) ∧
      ∀ t : ℝ≥0, Tendsto (fun n ↦ ((X z.1).excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / c n) atTop
        (𝓝 (ENNReal.ofReal (f t (X z.1))))) ∧
      (ξ z).restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (f r (X z.1))} ×ˢ Set.univ) =
        (X z.1).excursionPointMeasure a (f · (X z.1)) := by
    have hsand := ae_sandwich hξ (A := fun n ↦ longExcursions a (b n)) (fun n ↦ nullMeasurableSet_longExcursions (b n) ν)
      (fun n ↦ (hb n).1) (Eventually.of_forall fun n ↦ (hb n).2)
    filter_upwards [hmatch, hsand, hfst.quasiMeasurePreserving.ae h0, hfst.quasiMeasurePreserving.ae hperf,
      hfst.quasiMeasurePreserving.ae hd] with z h1 h2 h3 h4 h5
    obtain ⟨l, hl0, hlmono, hlcont, hlsupp, hlξ⟩ := DenseClock.exists_path_of_matched h1 h3 h4 h5
    have hlim : ∀ t : ℝ≥0, Tendsto (fun n ↦ ((X z.1).excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / c n) atTop
        (𝓝 (ENNReal.ofReal (l t))) := by
      intro t
      refine (ENNReal.tendsto_nhds ENNReal.ofReal_ne_top).2 fun ε hε ↦ ?_
      filter_upwards [h2 (l t).toNNReal ε hε] with n hn
      have h6 := ClockSupport.count_bounds hl0 hlmono hlcont hlsupp hlξ t (longExcursions a (b n))
      obtain ⟨h7, h8⟩ := (ENNReal.edist_le_iff_le_add_right _ _ _).1 (hn _ le_rfl _ h6.1 h6.2)
      exact ⟨tsub_le_iff_right.2 h8, h7⟩
    have hfl : (f · (X z.1)) = l := funext fun t ↦ countClock_eq (hl0 ▸ hlmono (bot_le : 0 ≤ t)) (hlim t)
    have hfl' : ∀ t, f t (X z.1) = l t := congrFun hfl
    simp only [hfl']
    exact ⟨⟨⟨hl0, hlmono, hlcont, hlsupp⟩, hlim⟩, hlξ⟩
  -- the path properties hold downstairs
  have hdown : ∀ᵐ ω ∂P, (f 0 (X ω) = 0 ∧ Monotone (f · (X ω)) ∧ Continuous (f · (X ω)) ∧
      (pathMeasure (f · (X ω))).support = closure ((X ω).timesAt a)) ∧
      ∀ t : ℝ≥0, Tendsto (fun n ↦ ((X ω).excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / c n) atTop
        (𝓝 (ENNReal.ofReal (f t (X ω)))) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hup] with ω hω
    exact hω.exists.choose_spec.1
  refine ⟨fun t ω ↦ f t (X ω), ⟨fun t ↦ ?_, ?_, f, fun t ↦ ?_, fun τ _ ↦ ?_⟩, ?_, Ω × unitInterval, inferInstance, P.prod volume,
    Prod.fst, ξ, hfst, fun ω ↦ ⟨(ω, 0), rfl⟩, hsf, hξ, ?_⟩
  · refine ENNReal.measurable_toReal.comp (Measurable.limsup fun n ↦ ?_)
    exact ((measurable_from_top (f := ENat.toENNReal)).comp
      (GapObservations.measurable_completed_long h𝓕 hX.adapted (b n) t)).div_const _
  · filter_upwards [hdown] with ω hω
    exact ⟨hω.1.1, hω.1.2.1, hω.1.2.2.1, hω.1.2.2.2.subset⟩
  · have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
    refine ENNReal.measurable_toReal.comp_aemeasurable (AEMeasurable.limsup fun n ↦ ?_)
    exact ((measurable_from_top (f := ENat.toENNReal)).comp_aemeasurable
      (GapObservations.aemeasurable_longCount (P := P.map X) (X := id) aemeasurable_id (b n) t)).div_const _
  · filter_upwards [hdown] with ω hω s _ hs t
    exact (countClock_shift hω.1.1 hω.1.2.1 hω.2 hs t).symm
  · filter_upwards [hdown] with ω hω
    exact hω.1.2.2.2
  · filter_upwards [hup] with z hz
    exact hz.2

end Kallenberg.Internal.LocalTime
