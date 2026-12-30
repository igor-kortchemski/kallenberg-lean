/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.LocalTime.FiveTypes
public import Kallenberg.Internal.LocalTime.RegenerativeSetFiveCases
public import Kallenberg.Internal.LocalTime.CriticalLength
public import Kallenberg.Internal.LocalTime.LastReturn
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.LocalTime.ThresholdLaws
import all Kallenberg.Internal.LocalTime.RegenerativeSetFiveCases
import all Kallenberg.Internal.LocalTime.LawScaling
import all Kallenberg.Internal.LocalTime.ThresholdLaws
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Auxiliary results: First gaps and positive recurrence time

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionIntensity`. The laws of
the first excursions longer than `h` are followed as `h` decreases to `0`. If the recurrence time is
positive, then the first of all excursions exists, and it is the first excursion longer than `h` for
small `h`. If the visits are nowhere dense without isolated points, then the first excursion longer
than `h` is short for small `h`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### Paths -/

/-- A gap is longer than `h` for all small `h > 0`. -/
private lemma eventually_mem_longGapStarts {C : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ gapStarts C) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), s ∈ longGapStarts C h := by
  have hcont : Continuous fun h : ℝ≥0 ↦ (s : ℝ≥0∞) + (h : ℝ≥0∞) := continuous_const.add ENNReal.continuous_coe
  have h0 : (s : ℝ≥0∞) + ((0 : ℝ≥0) : ℝ≥0∞) < gapEnd C s := by simpa using hs.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt hcont continuous_const).mem_nhds h0)] with h hh
  exact ⟨hs, hh⟩

/-- If there is a first gap, it is the first gap longer than `h` for all small `h > 0`. -/
private lemma eventually_nthLongGapStart_eq {C : Set ℝ≥0} {s : ℝ≥0} (hs : nthLongGapStart C 0 0 = s) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), nthLongGapStart C h 0 = s := by
  obtain ⟨hmem, hrank⟩ := GapRanks.nth_eq_coe_iff.1 hs
  filter_upwards [eventually_mem_longGapStarts hmem.1] with h hh
  refine GapRanks.nth_eq_coe_iff.2 ⟨hh, ?_⟩
  rw [Nat.cast_zero, Set.encard_eq_zero] at hrank ⊢
  refine Set.eq_empty_of_forall_notMem fun t ht ↦ ?_
  have ht0 : t ∈ longGapStarts C 0 ∩ Set.Iio s := ⟨⟨ht.1.1, by simpa using ht.1.1.2⟩, ht.2⟩
  rw [hrank] at ht0
  exact ht0

/-- If the visits are nowhere dense without isolated points, then the first excursion longer than
`h` is not longer than a fixed `k` for all small `h > 0`. -/
private lemma eventually_nthLongExcursion_notMem {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S} (h0 : 0 ∈ x.timesAt a)
    (hnd : IsNowhereDense (x.timesAt a)) (hpre : Preperfect (x.timesAt a)) {k : ℝ≥0} (hk : nthLongGapStart (x.timesAt a) k 0 ≠ ⊤) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), x.nthLongExcursion a h 0 ∉ thresholdSet a k := by
  set C : Set ℝ≥0 := x.timesAt a with hC
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hk
  obtain ⟨hsmem, hsrank⟩ := GapRanks.nth_eq_coe_iff.1 hs.symm
  rw [Nat.cast_zero, Set.encard_eq_zero] at hsrank
  have hspos : 0 < s := by
    refine pos_iff_ne_zero.2 fun hs0 ↦ ?_
    subst hs0
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hsmem.1.2
    obtain ⟨y, ⟨hyr, hyC⟩, hy0⟩ := preperfect_iff_nhds.1 hpre 0 h0 (Set.Iio r) (isOpen_Iio.mem_nhds (ENNReal.coe_lt_coe.1 hr0))
    have hle : gapEnd C 0 ≤ (y : ℝ≥0∞) := sInf_le ⟨y, ⟨pos_iff_ne_zero.2 hy0, hyC⟩, rfl⟩
    exact lt_irrefl _ (hr.trans_le (hle.trans (ENNReal.coe_le_coe.2 (le_of_lt hyr))))
  obtain ⟨t, ht, htC⟩ : ∃ t ∈ Set.Ioo 0 s, t ∉ closure C := by
    by_contra! hcon
    obtain ⟨t, ht⟩ := Set.nonempty_Ioo.2 hspos
    have hint : t ∈ interior (closure C) := interior_maximal hcon isOpen_Ioo ht
    rw [IsNowhereDense] at hnd
    rw [hnd] at hint
    exact hint
  have htU : t ∈ (closure C)ᶜ := htC
  rw [(compl_closure_eq_iUnion_gaps (subset_closure h0)).1] at htU
  obtain ⟨s', hs', hs't, -⟩ := Set.mem_iUnion₂.1 htU
  filter_upwards [eventually_mem_longGapStarts hs', self_mem_nhdsWithin] with h hh hhpos hmem
  have hne : nthLongGapStart C h 0 ≠ ⊤ :=
    (GapRanks.nth_ne_top_iff_of_pos hhpos).2 (by rw [Nat.cast_zero]; exact Set.encard_pos.2 ⟨s', hh⟩)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
  have hr' : (r : ℝ≥0∞) = nthLongGapStart C h 0 := hr
  obtain ⟨hrmem, hrrank⟩ := GapRanks.nth_eq_coe_iff.1 hr'.symm
  rw [Nat.cast_zero, Set.encard_eq_zero] at hrrank
  have hrs' : r ≤ s' := by
    by_contra! hlt
    exact (hrrank ▸ (⟨hh, hlt⟩ : s' ∈ longGapStarts C h ∩ Set.Iio r) : s' ∈ (∅ : Set ℝ≥0))
  have hrs : r < s := (hrs'.trans_lt hs't).trans ht.2
  obtain ⟨hp, hsum⟩ := excursionFrom_mem_excursionPaths hrmem.1
  have hlen : (k : ℝ≥0∞) < lifetime a (x.excursionFrom a r) := by
    have h1 : (k : ℝ≥0∞) < lifetime a (x.nthLongExcursion a h 0) := hmem
    rwa [CadlagPath.nthLongExcursion, ← hC, ← hr', ENNReal.toNNReal_coe] at h1
  rw [lifetime_eq_excursionLength hp] at hlen
  have hrk : r ∈ longGapStarts C k := by
    refine ⟨hrmem.1, ?_⟩
    rw [← hsum]
    exact ENNReal.add_lt_add_left ENNReal.coe_ne_top hlen
  exact (hsrank ▸ (⟨hrk, hrs⟩ : r ∈ longGapStarts C k ∩ Set.Iio s) : r ∈ (∅ : Set ℝ≥0))

/-- If the path has no visit to `a` in `(0, δ)`, then its recurrence time is positive. -/
private lemma returnTime_pos_of_forall {S : Type*} {a : S} {x : ℝ≥0 → S} {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ t : ℝ≥0, exitTime a x < t → x t = a → δ ≤ t) : 0 < returnTime a x := by
  refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 hδ : (0 : WithTop ℝ≥0) < (δ : WithTop ℝ≥0)) (le_sInf ?_)
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
  exact WithTop.coe_le_coe.2 (h t h1 h2)

/-- If the path stays at `a` during `[0, δ)`, then its recurrence time is positive. -/
private lemma returnTime_pos_of_Ico_subset {S : Type*} {a : S} {x : ℝ≥0 → S} {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ t ∈ Set.Ico 0 δ, x t = a) : 0 < returnTime a x := by
  refine returnTime_pos_of_forall hδ fun t ht _ ↦ ?_
  have hexit : (δ : WithTop ℝ≥0) ≤ exitTime a x := by
    refine le_sInf ?_
    rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
    exact WithTop.coe_le_coe.2 (not_lt.1 fun hlt ↦ hr (h r ⟨bot_le, hlt⟩))
  exact (WithTop.coe_lt_coe.1 (hexit.trans_lt ht)).le

/-- If the visits to `a` are locally finite in number, then the recurrence time is positive. -/
private lemma returnTime_pos_of_finite {S : Type*} {a : S} {x : ℝ≥0 → S} (h : ∀ t, ({r | x r = a} ∩ Set.Iic t).Finite) :
    0 < returnTime a x := by
  have hfin : (({r | x r = a} ∩ Set.Iic 1) \ {0}).Finite := (h 1).subset Set.sdiff_subset
  have hnhds : (({r | x r = a} ∩ Set.Iic 1) \ {0})ᶜ ∈ 𝓝 (0 : ℝ≥0) := hfin.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ, hδ, hsub⟩ := (nhds_bot_basis (α := ℝ≥0)).mem_iff.1 hnhds
  refine returnTime_pos_of_forall (lt_min hδ one_pos) fun t ht hta ↦ ?_
  by_contra! hlt
  have ht0 : 0 < t := WithTop.coe_lt_coe.1 (bot_le.trans_lt ht)
  exact hsub (hlt.trans_le (min_le_left _ _)) ⟨⟨hta, (hlt.trans_le (min_le_right _ _)).le⟩, ht0.ne'⟩

section FiniteIntensity

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

/-! ### The first excursion -/

/-- If the recurrence time is almost surely positive and `X` is not absorbed at `a`, then almost
surely there is a first excursion: the left end of the first gap is finite. -/
theorem FiniteIntensity.ae_nthLongGapStart_zero_ne_top [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hcrit : criticalExcursionLength a X P ≠ 0)
    (hret : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) : ∀ᵐ ω ∂P, nthLongGapStart ((X ω).timesAt a) 0 0 ≠ ⊤ := by
  obtain ⟨k, hk0, hk⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hcrit)
  filter_upwards [LastReturn.ae_locallyFinite h𝓕 hX h0 (h := 0) (Or.inr hret),
    ae_nthLongGapStart_ne_top h𝓕 hX h0 (ENNReal.coe_pos.1 hk0) hk] with ω hloc hne
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
  have hmem := (GapRanks.nth_eq_coe_iff.1 hs.symm).1
  refine (GapRanks.nth_ne_top_iff hloc).2 ?_
  rw [Nat.cast_zero]
  exact Set.encard_pos.2 ⟨s, hmem.1, by simpa using hmem.1.2⟩

/-- If the recurrence time is almost surely positive and `X` is not absorbed at `a`, then the first
excursion is almost surely an excursion path. -/
theorem FiniteIntensity.ae_first_zero_mem_excursionPaths [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hcrit : criticalExcursionLength a X P ≠ 0)
    (hret : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) : ∀ᵐ ω ∂P, (X ω).nthLongExcursion a 0 0 ∈ excursionPaths a := by
  filter_upwards [FiniteIntensity.ae_nthLongGapStart_zero_ne_top h𝓕 hX h0 hcrit hret] with ω hne
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
  have hs' : (s : ℝ≥0∞) = nthLongGapStart ((X ω).timesAt a) 0 0 := hs
  rw [CadlagPath.nthLongExcursion, ← hs', ENNReal.toNNReal_coe]
  exact (excursionFrom_mem_excursionPaths (GapRanks.nth_eq_coe_iff.1 hs'.symm).1.1).1

/-- The first excursion is a random variable. -/
theorem FiniteIntensity.measurable_first_zero [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) : Measurable fun ω ↦ (X ω).nthLongExcursion a 0 0 :=
  measurable_firstMark h𝓕 hX 0

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- An excursion law is not `0` if `X` is not absorbed at `a`. -/
theorem FiniteIntensity.measure_univ_ne_zero {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P)
    (hcrit : criticalExcursionLength a X P ≠ 0) : ν Set.univ ≠ 0 := by
  obtain ⟨k, hk0, hk⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hcrit)
  exact fun h ↦ hν.measure_ne_zero k (ENNReal.coe_pos.1 hk0) hk (measure_mono_null (Set.subset_univ _) h)

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- An excursion law is carried by the excursion paths. -/
private lemma measure_excursionPaths_eq {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) :
    ν (excursionPaths a) = ν Set.univ := by
  have h := measure_inter_conull (s := Set.univ) hν.measure_compl
  rwa [Set.univ_inter] at h

/-- The law of the first excursion longer than `h`, on a measurable set, in terms of the excursion
law. -/
private lemma measure_firstMark_mem [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P) {h : ℝ≥0} (hh : 0 < h)
    (hlt : (h : ℝ≥0∞) < criticalExcursionLength a X P) {B : Set (CadlagPath S)} (hB : MeasurableSet B) :
    P {ω | (X ω).nthLongExcursion a h 0 ∈ B} = (ν (longExcursions a h))⁻¹ * ν (longExcursions a h ∩ B) := by
  rw [← cond_apply' hB ν, ← (hν.hasLaw_first h hh hlt).map_eq]
  exact (Measure.map_apply (measurable_firstMark h𝓕 hX h) hB).symm

/-- The laws of the first excursions longer than `h` converge as `h` decreases to `0`, on a
measurable set of finite excursion measure. -/
private lemma tendsto_measure_firstMark [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P)
    (hcrit : criticalExcursionLength a X P ≠ 0) {B : Set (CadlagPath S)} (hB : MeasurableSet B) (hBtop : ν B ≠ ∞) :
    Tendsto (fun h : ℝ≥0 ↦ P {ω | (X ω).nthLongExcursion a h 0 ∈ B}) (𝓝[>] 0) (𝓝 ((ν Set.univ)⁻¹ * ν B)) := by
  have h1 := tendsto_measure_longExcursions_nhdsGT_zero a ν
  have h2 := tendsto_measure_longExcursions_nhdsGT_zero a (ν.restrict B)
  simp only [Measure.restrict_apply' hB] at h2
  rw [measure_excursionPaths_eq hν] at h1
  rw [Set.inter_comm, measure_inter_conull hν.measure_compl] at h2
  have h3 := ENNReal.Tendsto.mul (tendsto_inv_iff.2 h1) (Or.inr hBtop) h2
    (Or.inr (ENNReal.inv_ne_top.2 (FiniteIntensity.measure_univ_ne_zero hν hcrit)))
  refine h3.congr' ?_
  have hev : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0, (h : ℝ≥0∞) < criticalExcursionLength a X P :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds
      (by simpa using pos_iff_ne_zero.2 hcrit))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  exact (measure_firstMark_mem h𝓕 hX hν hh hlt hB).symm

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- An excursion law gives finite mass to the excursions longer than `h > 0`. -/
private lemma measure_thresholdSet_ne_top {ν : Measure (CadlagPath S)} [T1Space S] (hν : IsExcursionLaw a X ν P) {k : ℝ≥0} (hk : 0 < k) :
    ν (thresholdSet a k) ≠ ∞ := by
  rw [← measure_inter_conull hν.measure_compl, ← longExcursions_eq_thresholdSet_inter_excursionPaths]
  rcases lt_or_ge (k : ℝ≥0∞) (criticalExcursionLength a X P) with hlt | hle
  · exact hν.measure_ne_top k hk hlt
  · rw [hν.measure_eq_zero k hk hle]
    exact ENNReal.zero_ne_top

/-- If the recurrence time is positive, the law of the first excursion is the normalized excursion
law, on a measurable set of finite excursion measure. -/
private lemma measure_first_zero_eq [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) (hcrit : criticalExcursionLength a X P ≠ 0) (hret : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1)
    {B : Set (CadlagPath S)} (hB : MeasurableSet B) (hBtop : ν B ≠ ∞) :
    P {ω | (X ω).nthLongExcursion a 0 0 ∈ B} = (ν Set.univ)⁻¹ * ν B := by
  refine tendsto_nhds_unique (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝[>] (0 : ℝ≥0))
    ((FiniteIntensity.measurable_first_zero h𝓕 hX) hB) (fun h ↦ (measurable_firstMark h𝓕 hX h) hB) ?_)
    (tendsto_measure_firstMark h𝓕 hX hν hcrit hB hBtop)
  filter_upwards [FiniteIntensity.ae_nthLongGapStart_zero_ne_top h𝓕 hX h0 hcrit hret] with ω hne
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
  have hs' : (s : ℝ≥0∞) = nthLongGapStart ((X ω).timesAt a) 0 0 := hs
  filter_upwards [eventually_nthLongGapStart_eq hs'.symm] with h hh
  simp only [Set.mem_preimage, firstMark, CadlagPath.nthLongExcursion, hh, ← hs']

/-! ### Finite excursion laws -/

/-- If the recurrence time is almost surely positive, then the excursion law is finite. -/
theorem FiniteIntensity.isFiniteMeasure_of_ae_returnTime_pos [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) (hret : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) : IsFiniteMeasure ν := by
  by_cases hcrit : criticalExcursionLength a X P = 0
  · rw [eq_zero_of_criticalExcursionLength_eq_zero hν hcrit]
    infer_instance
  refine ⟨lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
  have hzero (n : ℕ) : ∀ᵐ ω ∂P, (X ω).nthLongExcursion a 0 0 ∉ thresholdSet a (seqStep 1 n) := by
    have h := measure_first_zero_eq h𝓕 hX h0 hν hcrit hret (measurableSet_thresholdSet a (seqStep 1 n))
      (measure_thresholdSet_ne_top hν (seqStep_pos one_pos n))
    rw [htop, ENNReal.inv_top, zero_mul] at h
    exact measure_eq_zero_iff_ae_notMem.1 h
  obtain ⟨ω, h1, h2⟩ := ((ae_all_iff.2 hzero).and (FiniteIntensity.ae_first_zero_mem_excursionPaths h𝓕 hX h0 hcrit hret)).exists
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2.1
  obtain ⟨n, hn⟩ := exists_seqStep_le one_pos (ENNReal.coe_pos.1 hr0)
  refine h1 n ?_
  change (seqStep 1 n : ℝ≥0∞) < lifetime a _
  rw [lifetime_eq_excursionLength h2]
  exact (ENNReal.coe_le_coe.2 hn).trans_lt hr

/-- If the recurrence time is almost surely positive and `X` is not absorbed at `a`, then the law of
the first excursion is the excursion law, normalized to be a probability measure. -/
theorem FiniteIntensity.map_first_zero_eq_cond [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) (hcrit : criticalExcursionLength a X P ≠ 0) (hret : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    P.map (fun ω ↦ (X ω).nthLongExcursion a 0 0) = cond ν Set.univ := by
  have hfin : IsFiniteMeasure ν := FiniteIntensity.isFiniteMeasure_of_ae_returnTime_pos h𝓕 hX h0 hν hret
  ext B hB
  rw [cond_apply' hB, Set.univ_inter, Measure.map_apply (FiniteIntensity.measurable_first_zero h𝓕 hX) hB]
  exact measure_first_zero_eq h𝓕 hX h0 hν hcrit hret hB (measure_ne_top ν B)

/-- If the recurrence time is almost surely positive and `X` is not absorbed at `a`, then the law of
the first excursion is itself an excursion law of `X` at `a`: it is carried by the excursion paths,
its conditional laws on the excursions longer than `h` are the laws of the first such excursions,
and it does not charge the excursions longer than the critical length. -/
theorem FiniteIntensity.law_first_zero [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hcrit : criticalExcursionLength a X P ≠ 0)
    (hret : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1) :
    IsExcursionLaw a X (P.map fun ω ↦ (X ω).nthLongExcursion a 0 0) P := by
  obtain ⟨ν, hν, -⟩ := exists_isExcursionLaw h𝓕 hX h0
  have hfin : IsFiniteMeasure ν := FiniteIntensity.isFiniteMeasure_of_ae_returnTime_pos h𝓕 hX h0 hν hret
  have hne := FiniteIntensity.measure_univ_ne_zero hν hcrit
  have hinv : (ν Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hne
  have hr : 0 < ((ν Set.univ)⁻¹).toNNReal := ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.2 (measure_ne_top ν _)) hinv
  have heq : cond ν Set.univ = ((ν Set.univ)⁻¹).toNNReal • ν := by
    rw [ProbabilityTheory.cond, Measure.restrict_univ, ← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal hinv]
  rw [FiniteIntensity.map_first_zero_eq_cond h𝓕 hX h0 hν hcrit hret, heq]
  exact isExcursionLaw_smul hν hr

/-! ### Infinite excursion laws and classification -/

/-- If the visits to `a` are almost surely nowhere dense without isolated points, then the excursion
law is infinite. -/
theorem FiniteIntensity.not_isFiniteMeasure_of_ae_isNowhereDense_preperfect [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) (h : ∀ᵐ ω ∂P, IsNowhereDense ((X ω).timesAt a) ∧ Preperfect ((X ω).timesAt a)) :
    ¬ IsFiniteMeasure ν := by
  intro hfin
  have hcrit : criticalExcursionLength a X P ≠ 0 := fun hcrit ↦ by
    obtain ⟨ω, h1, h2, -⟩ := (((critical_zero_iff_const h0).1 hcrit).and h).exists
    have huniv : (X ω).timesAt a = Set.univ := Set.eq_univ_of_forall h1
    rw [huniv, IsNowhereDense, closure_univ, interior_univ] at h2
    exact Set.univ_nonempty.ne_empty h2
  obtain ⟨k, hk0, hk⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hcrit)
  have hkpos : 0 < k := ENNReal.coe_pos.1 hk0
  have hE := measurableSet_thresholdSet a k
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) (𝓝[>] (0 : ℝ≥0)) MeasurableSet.empty
    (As := fun h ↦ {ω | (X ω).nthLongExcursion a h 0 ∈ thresholdSet a k}) (fun h ↦ (measurable_firstMark h𝓕 hX h) hE) (by
      filter_upwards [h0, h, ae_nthLongGapStart_ne_top h𝓕 hX h0 hkpos hk] with ω h0 h hne
      filter_upwards [eventually_nthLongExcursion_notMem h0 h.1 h.2 hne] with r hr
      exact iff_of_false hr (Set.notMem_empty ω))
  have hzero := tendsto_nhds_unique hlim (tendsto_measure_firstMark h𝓕 hX hν hcrit hE (measure_ne_top ν _))
  rw [measure_empty] at hzero
  rcases mul_eq_zero.1 hzero.symm with h1 | h1
  · exact measure_ne_top ν _ (ENNReal.inv_eq_zero.1 h1)
  · refine hν.measure_ne_zero k hkpos hk (measure_mono_null (fun u hu ↦ ?_) h1)
    exact ((mem_longExcursions_iff (a := a) (h := k) (u := u)).1 hu).1

omit [IsProbabilityMeasure P] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] in
/-- In the first three of the five cases for the set of visits to `a`, the recurrence time is almost
surely positive. -/
theorem FiniteIntensity.ae_returnTime_pos_of_regenerativeSetCase (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (h : RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 0 ∨ RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 1 ∨
      RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 2) : ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1 := by
  rcases h with h | h | h
  · filter_upwards [h] with ω hω
    exact returnTime_pos_of_finite hω
  · filter_upwards [h] with ω hω
    exact returnTime_pos_of_Ico_subset one_pos fun t _ ↦ (hω ▸ Set.mem_univ t : t ∈ (X ω).timesAt a)
  · filter_upwards [ae_firstInterval_of_hasExponentialIntervals h0 h] with ω ⟨δ, hδ, hsub, _⟩
    exact returnTime_pos_of_Ico_subset hδ fun t ht ↦ hsub ht

/-- The excursion law is finite iff the set of visits to `a` is almost surely locally finite, or
almost surely the whole half-line, or a locally finite union of intervals with exponential lengths:
these are the first three of the five cases. -/
theorem FiniteIntensity.isFiniteMeasure_iff_regenerativeSetCase [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) :
    IsFiniteMeasure ν ↔ RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 0 ∨ RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 1 ∨
      RegenerativeSetCase (fun ω ↦ (X ω).timesAt a) P 2 := by
  refine ⟨fun hfin ↦ ?_, fun h ↦ FiniteIntensity.isFiniteMeasure_of_ae_returnTime_pos h𝓕 hX h0 hν
    (FiniteIntensity.ae_returnTime_pos_of_regenerativeSetCase h0 h)⟩
  obtain ⟨⟨i, hi, -⟩, -⟩ := Kallenberg.existsUnique_regenerativeSetCase_of_isRegenerativeAt h𝓕 hX h0
  have hperf (h : ∀ᵐ ω ∂P, IsNowhereDense ((X ω).timesAt a) ∧ Preperfect ((X ω).timesAt a)) : False :=
    FiniteIntensity.not_isFiniteMeasure_of_ae_isNowhereDense_preperfect h𝓕 hX h0 hν h hfin
  match i, hi with
  | 0, hi => exact Or.inl hi
  | 1, hi => exact Or.inr (Or.inl hi)
  | 2, hi => exact Or.inr (Or.inr hi)
  | 3, hi => exact (hperf (Eventually.mono hi fun _ h ↦ ⟨h.1, h.2.1⟩)).elim
  | 4, hi => exact (hperf (Eventually.mono hi fun _ h ↦ ⟨h.1, h.2.1⟩)).elim

/-- [kallenberg2021], Lemma 29.10 (iii): the excursion law is bounded iff the recurrence time is
almost surely positive. The recurrence time is the first return to `a` after the first exit, as
before Theorem 13.13. It is positive if `a` is absorbing, if `X` stays at `a` for an exponential
time, and if the visits to `a` are isolated. It is not needed that the closure of `Ξ` is almost
surely perfect, which would exclude the last case. -/
theorem isFiniteMeasure_iff_ae_returnTime_pos [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) : IsFiniteMeasure ν ↔ ∀ᵐ ω ∂P, 0 < returnTime a (X ω).1 :=
  ⟨fun hfin ↦ FiniteIntensity.ae_returnTime_pos_of_regenerativeSetCase h0
    ((FiniteIntensity.isFiniteMeasure_iff_regenerativeSetCase h𝓕 hX h0 hν).1 hfin),
    FiniteIntensity.isFiniteMeasure_of_ae_returnTime_pos h𝓕 hX h0 hν⟩

/-- If the excursion law is finite and `X` is not absorbed at `a`, then the law of the first
excursion is the excursion law, normalized to be a probability measure. -/
theorem FiniteIntensity.map_first_zero_eq_cond_of_isFiniteMeasure [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)}
    (hν : IsExcursionLaw a X ν P) (hcrit : criticalExcursionLength a X P ≠ 0) (hfin : IsFiniteMeasure ν) :
    P.map (fun ω ↦ (X ω).nthLongExcursion a 0 0) = cond ν Set.univ :=
  FiniteIntensity.map_first_zero_eq_cond h𝓕 hX h0 hν hcrit ((isFiniteMeasure_iff_ae_returnTime_pos h𝓕 hX h0 hν).1 hfin)

end FiniteIntensity

end Kallenberg.Internal.LocalTime
