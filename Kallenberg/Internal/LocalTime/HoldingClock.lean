/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.LocalTime.FiveTypes
public import Kallenberg.LocalTime.RegenerativeSets
public import Kallenberg.Internal.LocalTime.OccupationDichotomy
public import Kallenberg.Internal.LocalTime.CriticalLength
public import Kallenberg.Internal.LocalTime.FiniteIntensity
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapObservations
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.GapRanks
public import Kallenberg.Internal.LocalTime.LastReturn
public import Kallenberg.Internal.LocalTime.MarkedArrivals
public import Kallenberg.Internal.LocalTime.StoppedMarks
public import Kallenberg.Internal.LocalTime.VisitRestart
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.PointProcesses.ExponentialSpacing
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import all Kallenberg.Internal.LocalTime.GapPaths
import all Kallenberg.Internal.PointProcesses.ExponentialSpacing

/-! # Auxiliary results: Exponential holding with arbitrary normalization

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`.

If `X` stays at `a` for an exponential time, the local time is a multiple of the time spent at `a`.
The first holding time is independent of the first excursion, by regeneration at a fixed time on the
event that `X` has not left `a` before. So the pairs (holding time, excursion), continued to an
i.i.d. sequence, are the spacings and the marks of a Poisson process, and the time spent at `a`
before an excursion is the sum of the holding times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### Occupation of a set of times and its gaps -/

section Sets

variable {C : Set ℝ≥0}

/-- The Lebesgue measure of a set of times on a bounded interval is finite. -/
private lemma occupation_ne_top (C : Set ℝ≥0) (t : ℝ≥0) : lebesgueNNReal (C ∩ Set.Iic t) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]; exact ENNReal.coe_ne_top)
    (measure_mono Set.inter_subset_right)

/-- A set that starts with the interval `[0, g)` and has a gap at `g` has its first gap at `g`. -/
private lemma nthLongGapStart_zero_eq {g : ℝ≥0} (hg : 0 < g) (hsub : Set.Ico 0 g ⊆ C) (hend : (g : ℝ≥0∞) < gapEnd C g) :
    nthLongGapStart C 0 0 = g := by
  refine GapRanks.nth_eq_coe_iff.2 ⟨⟨⟨?_, hend⟩, by simpa using hend⟩, ?_⟩
  · refine closure_mono hsub ?_
    rw [closure_Ico hg.ne]
    exact ⟨hg.le, le_rfl⟩
  · rw [Nat.cast_zero, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun t ⟨ht, htg⟩ ↦ ?_
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht.1.2
    obtain ⟨q, hq1, hq2⟩ := exists_between (lt_min (ENNReal.coe_lt_coe.1 hr1) (Set.mem_Iio.1 htg))
    have h1 : gapEnd C t ≤ (q : ℝ≥0∞) := sInf_le ⟨q, ⟨hq1, hsub ⟨bot_le, hq2.trans_le (min_le_right _ _)⟩⟩, rfl⟩
    exact absurd (hr2.trans_le h1) (not_lt.2 (ENNReal.coe_le_coe.2 (hq2.trans_le (min_le_left _ _)).le))

/-- A set of times that contains its limits from the right differs from its closure by a set of left
ends of gaps. -/
private lemma closure_sdiff_subset (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) : closure C \ C ⊆ gapStarts C := by
  rintro t ⟨ht, htC⟩
  refine ⟨ht, ?_⟩
  by_contra hle
  refine htC (hC t ((nhdsGT_basis t).frequently_iff.2 fun u hu ↦ ?_))
  obtain ⟨_, ⟨r, ⟨hr1, hr2⟩, rfl⟩, hr3⟩ := sInf_lt_iff.1 ((not_lt.1 hle).trans_lt (ENNReal.coe_lt_coe.2 hu))
  exact ⟨r, ⟨hr1, ENNReal.coe_lt_coe.1 hr3⟩, hr2⟩

/-- No time is spent in a set during one of its gaps. -/
private lemma occupation_gap {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) ≤ gapEnd C s) :
    lebesgueNNReal (C ∩ Set.Iic t) = lebesgueNNReal (C ∩ Set.Iic s) := by
  refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.2 hst)))
  calc lebesgueNNReal (C ∩ Set.Iic t) ≤ lebesgueNNReal (C ∩ Set.Iic s ∪ {t}) := by
        refine measure_mono fun r hr ↦ ?_
        rcases le_or_gt r s with h | h
        · exact Or.inl ⟨hr.1, h⟩
        · have h1 : gapEnd C s ≤ (r : ℝ≥0∞) := sInf_le ⟨r, ⟨h, hr.1⟩, rfl⟩
          exact Or.inr (le_antisymm hr.2 (ENNReal.coe_le_coe.1 (ht.trans h1)))
    _ ≤ lebesgueNNReal (C ∩ Set.Iic s) + lebesgueNNReal {t} := measure_union_le _ _
    _ = lebesgueNNReal (C ∩ Set.Iic s) := by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton, add_zero]

/-- All the time is spent in a set during an interval without gaps. -/
private lemma occupation_hold (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (h0 : 0 ∈ C) {e s : ℝ≥0} (hes : e ≤ s)
    (hno : ∀ r ∈ gapStarts C, r < s → gapEnd C r ≤ e) :
    lebesgueNNReal (C ∩ Set.Iic s) = lebesgueNNReal (C ∩ Set.Iic e) + (s - e) := by
  rw [← measure_inter_add_sdiff (μ := lebesgueNNReal) (C ∩ Set.Iic s) (measurableSet_Iic (a := e))]
  have h1 : C ∩ Set.Iic s ∩ Set.Iic e = C ∩ Set.Iic e := by
    ext r
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, le_trans h.2 hes⟩, h.2⟩⟩
  rw [h1, ← Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  congr 1
  refine le_antisymm (measure_mono fun r hr ↦ ⟨not_le.1 hr.2, hr.1.2⟩) ?_
  have hsub : Set.Ioc e s ⊆ (C ∩ Set.Iic s) \ Set.Iic e ∪ (gapStarts C ∪ {s}) := by
    intro r hr
    by_cases hrC : r ∈ C
    · exact Or.inl ⟨⟨hrC, hr.2⟩, not_le.2 hr.1⟩
    refine Or.inr ?_
    rcases eq_or_lt_of_le hr.2 with rfl | hrs
    · exact Or.inr rfl
    refine Or.inl ?_
    by_cases hrc : r ∈ closure C
    · exact closure_sdiff_subset hC ⟨hrc, hrC⟩
    · have h2 : r ∈ (closure C)ᶜ := hrc
      rw [(compl_closure_eq_iUnion_gaps (subset_closure h0)).1] at h2
      obtain ⟨g, hg, hgr, hrg⟩ := Set.mem_iUnion₂.1 h2
      exact absurd (hrg.trans_le (hno g hg (hgr.trans hrs))) (not_lt.2 (ENNReal.coe_le_coe.2 hr.1.le))
  have hsing : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  have hnull : lebesgueNNReal (gapStarts C ∪ {s}) = 0 :=
    ((countable_gapStarts C).union (Set.countable_singleton s)).measure_zero _
  calc lebesgueNNReal (Set.Ioc e s) ≤ lebesgueNNReal ((C ∩ Set.Iic s) \ Set.Iic e) + lebesgueNNReal (gapStarts C ∪ {s}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = lebesgueNNReal ((C ∩ Set.Iic s) \ Set.Iic e) := by rw [hnull, add_zero]

end Sets

/-! ### One path -/

section Paths

variable {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S}

/-- Every gap is a gap longer than `0`. -/
private lemma mem_longGapStarts_zero {C : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ gapStarts C) : s ∈ longGapStarts C 0 :=
  ⟨hs, by simpa using hs.2⟩

/-- The time spent at `a` before the gap number `n` is the sum of the first `n + 1` holding times.
-/
private lemma occupation_nth [T1Space S] (hloc : ∀ t : ℝ≥0, (longGapStarts (x.timesAt a) 0 ∩ Set.Iic t).Finite) (h0 : x.1 0 = a)
    (n : ℕ) : ∀ s : ℝ≥0, nthLongGapStart (x.timesAt a) 0 n = s →
      (lebesgueNNReal (x.timesAt a ∩ Set.Iic s)).toReal = ∑ k ∈ Finset.range (n + 1), StoppedMarks.wait a 0 k x := by
  have hC := timesAt_rightClosed x a
  have h0' : (0 : ℝ≥0) ∈ x.timesAt a := h0
  induction n with
  | zero =>
    intro s hs
    obtain ⟨-, hrank⟩ := GapRanks.nth_eq_coe_iff.1 hs
    rw [Nat.cast_zero, Set.encard_eq_zero] at hrank
    have h1 := occupation_hold hC h0' (zero_le (a := s)) fun r hr hrs ↦
      absurd (show r ∈ longGapStarts (x.timesAt a) 0 ∩ Set.Iio s from ⟨mem_longGapStarts_zero hr, hrs⟩) (hrank ▸ Set.notMem_empty r)
    have h2 : lebesgueNNReal (x.timesAt a ∩ Set.Iic 0) = 0 :=
      measure_mono_null (fun r hr ↦ Set.mem_singleton_iff.2 (le_antisymm hr.2 zero_le)) (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    rw [h1, h2, zero_add, Finset.sum_range_one, StoppedMarks.wait, StoppedMarks.previousEnd, hs]
    simp
  | succ n ih =>
    intro s hs
    have hne : nthLongGapStart (x.timesAt a) 0 (n + 1) ≠ ⊤ := by rw [hs]; exact ENNReal.coe_ne_top
    have hlt := GapRanks.nth_lt_succ hloc hne
    obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = nthLongGapStart (x.timesAt a) 0 n := ⟨_, ENNReal.coe_toNNReal hlt.ne_top⟩
    obtain ⟨hrmem, hrrank⟩ := GapRanks.nth_eq_coe_iff.1 hr.symm
    obtain ⟨hsmem, hsrank⟩ := GapRanks.nth_eq_coe_iff.1 hs
    rw [← hr, hs, ENNReal.coe_lt_coe] at hlt
    have hle := gapEnd_le_of_mem_closure hlt hsmem.1.1
    obtain ⟨e, he⟩ : ∃ e : ℝ≥0, (e : ℝ≥0∞) = gapEnd (x.timesAt a) r :=
      ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)⟩
    have hre : r < e := ENNReal.coe_lt_coe.1 (he ▸ hrmem.1.2)
    have hes : e ≤ s := ENNReal.coe_le_coe.1 (he ▸ hle)
    have hno : ∀ g ∈ gapStarts (x.timesAt a), g < s → gapEnd (x.timesAt a) g ≤ e := by
      intro g hg hgs
      rcases lt_trichotomy g r with h | rfl | h
      · exact (gapEnd_le_of_mem_closure h hrmem.1.1).trans (ENNReal.coe_le_coe.2 hre.le)
      · exact he.ge
      · have h1 := GapRanks.encard_Iio_lt_encard_Iio hloc hrmem h
        have h2 := GapRanks.encard_Iio_lt_encard_Iio hloc (mem_longGapStarts_zero hg) hgs
        rw [hrrank] at h1
        rw [hsrank] at h2
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h2.ne_top
        rw [← hk] at h1 h2
        have h3 : n < k := by exact_mod_cast h1
        have h4 : k < n + 1 := by exact_mod_cast h2
        omega
    rw [Finset.sum_range_succ, ← ih r hr.symm, occupation_hold hC h0' hes hno, occupation_gap hre.le he.le, StoppedMarks.wait,
      StoppedMarks.previousEnd, hs, ← hr, ENNReal.toNNReal_coe, ← he, ENNReal.toReal_add (occupation_ne_top _ _) (by finiteness),
      ENNReal.toReal_sub_of_le (ENNReal.coe_le_coe.2 hes) ENNReal.coe_ne_top]

/-- If the path is at `a` at a time `s` before its first gap, then the first excursion of the path
shifted by `s` is the first excursion of the path. -/
private lemma first_shift {s g : ℝ≥0} (hxs : x.1 s = a) (hsg : s ≤ g) (hg : nthLongGapStart (x.timesAt a) 0 0 = g) :
    (x.shift s).nthLongExcursion a 0 0 = x.nthLongExcursion a 0 0 := by
  obtain ⟨-, hstart, hgap, -⟩ := shift_gaps hxs
  obtain ⟨hgm, hrank⟩ := GapRanks.nth_eq_coe_iff.1 hg
  rw [Nat.cast_zero, Set.encard_eq_zero] at hrank
  have hsum : s + (g - s) = g := add_tsub_cancel_of_le hsg
  have h1 : g - s ∈ gapStarts ((x.shift s).timesAt a) := (hstart _).2 (by rw [hsum]; exact hgm.1)
  have h2 : nthLongGapStart ((x.shift s).timesAt a) 0 0 = ((g - s : ℝ≥0) : ℝ≥0∞) := by
    refine GapRanks.nth_eq_coe_iff.2 ⟨mem_longGapStarts_zero h1, ?_⟩
    rw [Nat.cast_zero, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun r ⟨hr, hrs⟩ ↦ ?_
    have h3 : s + r ∈ longGapStarts (x.timesAt a) 0 ∩ Set.Iio g :=
      ⟨mem_longGapStarts_zero ((hstart r).1 hr.1), by
        have h4 := add_lt_add_right (Set.mem_Iio.1 hrs) s
        rwa [hsum] at h4⟩
    rw [hrank] at h3
    exact h3
  rw [CadlagPath.nthLongExcursion, CadlagPath.nthLongExcursion, h2, hg, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe, ← (hgap _ h1).2, hsum]

/-- A multiple of the time spent at `a` starts at `0`, is nondecreasing and continuous, and its
measure is the multiple of Lebesgue measure on the visits. -/
private lemma occupation_path (C : Set ℝ≥0) (κ : ℝ≥0) :
    (κ : ℝ) * (lebesgueNNReal (C ∩ Set.Iic 0)).toReal = 0 ∧ (Monotone fun t ↦ (κ : ℝ) * (lebesgueNNReal (C ∩ Set.Iic t)).toReal) ∧
      (Continuous fun t ↦ (κ : ℝ) * (lebesgueNNReal (C ∩ Set.Iic t)).toReal) ∧
      pathMeasure (fun t ↦ (κ : ℝ) * (lebesgueNNReal (C ∩ Set.Iic t)).toReal) = (κ : ℝ≥0∞) • lebesgueNNReal.restrict C := by
  let ν : Measure ℝ≥0 := lebesgueNNReal.restrict C
  have hν0 (r : ℝ≥0) : ν {r} = 0 :=
    le_antisymm ((Measure.restrict_apply_le C _).trans_eq (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton r)) zero_le
  have hval (t : ℝ≥0) : lebesgueNNReal (C ∩ Set.Iic t) = ν (Set.Ioc 0 t) := by
    have h1 : ν (Set.Iic t) = lebesgueNNReal (C ∩ Set.Iic t) := by
      rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
    rw [← h1]
    refine le_antisymm ?_ (measure_mono Set.Ioc_subset_Iic_self)
    calc ν (Set.Iic t) ≤ ν ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs ↦ by
          rcases eq_or_ne s 0 with rfl | h
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h, hs⟩
      _ ≤ ν {0} + ν (Set.Ioc 0 t) := measure_union_le _ _
      _ = ν (Set.Ioc 0 t) := by rw [hν0, zero_add]
  have hfun : (fun t ↦ (lebesgueNNReal (C ∩ Set.Iic t)).toReal) = fun t ↦ (ν (Set.Ioc 0 t)).toReal :=
    funext fun t ↦ by rw [hval]
  obtain ⟨h1, h2, h3⟩ := Kallenberg.Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc (hν0 0) fun t ↦ hval t ▸ occupation_ne_top C t
  have hc := (Kallenberg.Internal.StochasticCalculus.continuous_iff_pathMeasure_singleton h1 h2).2 fun t ↦ by rw [h3, hν0]
  rw [← hfun] at h1 h2 h3 hc
  refine ⟨?_, fun s t hst ↦ mul_le_mul_of_nonneg_left (h1 hst) (NNReal.coe_nonneg κ), hc.const_mul _, ?_⟩
  · rw [hval]
    simp
  · rw [Kallenberg.Internal.StochasticCalculus.pathMeasure_const_mul h1 h2 (NNReal.coe_nonneg κ), h3, ENNReal.ofReal_coe_nnreal]

/-- The points of a marked sequence at the levels up to the last one of the clock `l` are the
excursions with their levels, if the arrivals and the marks of the existing ranks are the levels and
the excursions, and if the clock stops at an infinite gap. -/
private lemma restrict_points_eq [MeasurableSpace S] {w : ℕ → ℝ × CadlagPath S} {l : ℝ≥0 → ℝ}
    (hloc : ∀ t : ℝ≥0, (longGapStarts (x.timesAt a) 0 ∩ Set.Iic t).Finite)
    (hobs : ∀ (n : ℕ) (s : ℝ≥0), nthLongGapStart (x.timesAt a) 0 n = s → arrival w n = (l s).toNNReal ∧ (w n).2 = x.excursionFrom a s)
    (hmono : StrictMono (arrival w))
    (hlast : ∀ n, nthLongGapStart (x.timesAt a) 0 n = ⊤ →
      ∃ k < n, ∃ s : ℝ≥0, nthLongGapStart (x.timesAt a) 0 k = s ∧ ∀ t, l t ≤ l s) :
    (points w).restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ t, ENNReal.ofReal (l t)} ×ˢ Set.univ) = x.excursionPointMeasure a l := by
  classical
  have hE : MeasurableSet ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ t, ENNReal.ofReal (l t)} ×ˢ (Set.univ : Set (CadlagPath S))) :=
    (measurableSet_le measurable_coe_nnreal_ennreal measurable_const).prod MeasurableSet.univ
  have hrank : ∀ s : gapStarts (x.timesAt a), ∃ n : ℕ, nthLongGapStart (x.timesAt a) 0 n = (s : ℝ≥0) := by
    intro s
    have hfin : (longGapStarts (x.timesAt a) 0 ∩ Set.Iio (s : ℝ≥0)).Finite :=
      (hloc s).subset (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
    exact ⟨_, GapRanks.nth_eq_coe_iff.2 ⟨mem_longGapStarts_zero s.2, hfin.encard_eq_coe⟩⟩
  choose g hg using hrank
  have hginj : Function.Injective g := fun s t hst ↦ by
    have h1 := hg s
    rw [hst, hg t] at h1
    exact Subtype.ext (ENNReal.coe_injective h1).symm
  have hmem (n : ℕ) : (arrival w n, (w n).2) ∈ ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ t, ENNReal.ofReal (l t)} ×ˢ (Set.univ : Set (CadlagPath S))) ↔
      nthLongGapStart (x.timesAt a) 0 n ≠ ⊤ := by
    refine ⟨fun h htop ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨k, hkn, s, hs, hmax⟩ := hlast n htop
      have h1 : (arrival w n : ℝ≥0∞) ≤ (arrival w k : ℝ≥0∞) := by
        refine le_trans h.1 (iSup_le fun t ↦ ?_)
        rw [(hobs k s hs).1]
        exact ENNReal.ofReal_le_ofReal (hmax t)
      exact absurd (hmono hkn) (not_lt.2 (ENNReal.coe_le_coe.1 h1))
    · refine ⟨?_, Set.mem_univ _⟩
      change (arrival w n : ℝ≥0∞) ≤ _
      rw [(hobs n _ (ENNReal.coe_toNNReal h).symm).1]
      exact le_iSup (fun t ↦ ENNReal.ofReal (l t)) _
  ext B hB
  rw [points, Measure.restrict_sum _ hE, CadlagPath.excursionPointMeasure, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  have hzero : Function.support (fun n ↦ ((Measure.dirac (arrival w n, (w n).2)).restrict
      ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ t, ENNReal.ofReal (l t)} ×ˢ (Set.univ : Set (CadlagPath S)))) B) ⊆ Set.range g := by
    intro n hn
    have h1 : nthLongGapStart (x.timesAt a) 0 n ≠ ⊤ := by
      refine (hmem n).1 (by_contra fun h2 ↦ hn ?_)
      beta_reduce
      rw [MeasureTheory.restrict_dirac' hE, ite_eq_right h2, Measure.coe_zero, Pi.zero_apply]
    obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ≥0∞) = nthLongGapStart (x.timesAt a) 0 n := ⟨_, ENNReal.coe_toNNReal h1⟩
    obtain ⟨hs1, hs2⟩ := GapRanks.nth_eq_coe_iff.1 hs.symm
    refine ⟨⟨s, hs1.1⟩, ?_⟩
    have h2 := (GapRanks.nth_eq_coe_iff.1 (hg ⟨s, hs1.1⟩)).2
    rw [hs2] at h2
    exact_mod_cast h2.symm
  rw [← hginj.tsum_eq hzero]
  refine tsum_congr fun s ↦ ?_
  obtain ⟨h1, h2⟩ := hobs _ _ (hg s)
  rw [MeasureTheory.restrict_dirac' hE, ite_eq_left ((hmem _).2 (by rw [hg]; exact ENNReal.coe_ne_top)), h1, h2]

end Paths

/-! ### The first holding time and the first excursion -/

section Law

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If the visits form intervals with exponential lengths, then the first interval `[0, γ)` has an
exponential length and is followed by a gap. -/
private lemma exists_first_holding {Ξ : Ω → Set ℝ≥0} (h0 : ∀ᵐ ω ∂P, 0 ∈ Ξ ω) (he : HasExponentialIntervals Ξ P) :
    ∃ (α : ℝ≥0) (γ : Ω → ℝ≥0), 0 < α ∧
      (∀ᵐ ω ∂P, 0 < γ ω ∧ Set.Ico 0 (γ ω) ⊆ Ξ ω ∧ γ ω ∉ Ξ ω ∧ (γ ω : ℝ≥0∞) < gapEnd (Ξ ω) (γ ω)) ∧
        ∀ u : ℝ≥0, P {ω | u < γ ω} = ENNReal.ofReal (Real.exp (-(α * u))) := by
  obtain ⟨α, σ, γ, hα, -, -, hpath, htail⟩ := he
  refine ⟨α, γ 0, hα, ?_, fun u ↦ ?_⟩
  · filter_upwards [h0, hpath] with ω h0 ⟨hσ0, hσ, _, hΞ⟩
    have hmono : Monotone fun n ↦ σ n ω := monotone_nat_of_le_succ fun n ↦ by
      rcases hσ n with h | h
      · rw [h]; exact le_top
      · exact le_self_add.trans h.le
    have hlt : (γ 0 ω : WithTop ℝ≥0) < σ 1 ω := by
      rcases hσ 0 with h | h
      · exact (WithTop.coe_lt_top _).trans_eq h.symm
      · rwa [hσ0, zero_add] at h
    have hmem : ∀ t ∈ Ξ ω, t < γ 0 ω ∨ σ 1 ω ≤ (t : WithTop ℝ≥0) := by
      intro t ht
      rw [hΞ] at ht
      obtain ⟨n, h1, h2⟩ := ht
      cases n with
      | zero =>
        rw [hσ0, zero_add] at h2
        exact Or.inl (WithTop.coe_lt_coe.1 h2)
      | succ n => exact Or.inr ((hmono (Nat.le_add_left 1 n)).trans h1)
    refine ⟨?_, fun t ht ↦ ?_, fun h ↦ ?_, ?_⟩
    · rcases hmem 0 h0 with h | h
      · exact h
      · exact absurd (WithTop.coe_lt_coe.1 (hlt.trans_le h)) (not_lt_of_ge bot_le)
    · rw [hΞ]
      refine ⟨0, ?_, ?_⟩
      · rw [hσ0]
        exact WithTop.coe_le_coe.2 (bot_le : (0 : ℝ≥0) ≤ t)
      · rw [hσ0, zero_add]
        exact WithTop.coe_lt_coe.2 ht.2
    · rcases hmem _ h with h | h
      · exact lt_irrefl _ h
      · exact lt_irrefl _ (hlt.trans_le h)
    · have h1 : σ 1 ω ≤ gapEnd (Ξ ω) (γ 0 ω) := by
        refine le_sInf ?_
        rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
        exact (hmem t ht2).resolve_left (not_lt.2 ht1.le)
      exact hlt.trans_le h1
  · have h1 := htail 1 fun _ ↦ u
    rw [Fin.prod_univ_one] at h1
    have h2 : P {ω | ∀ i : Fin 1, σ i ω ≠ ⊤} = 1 := by
      rw [← measure_univ (μ := P)]
      refine measure_congr (eventuallyEqSet_iff.2 ?_)
      filter_upwards [hpath] with ω h
      refine ⟨fun _ ↦ Set.mem_univ _, fun _ i ↦ ?_⟩
      rw [Fin.eq_zero i, Fin.val_zero, h.1]
      exact WithTop.zero_ne_top
    rw [h2, one_mul] at h1
    rw [← h1]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hpath] with ω h
    refine ⟨fun h3 i ↦ ?_, fun h3 ↦ (h3 0).2⟩
    rw [Fin.eq_zero i, Fin.val_zero, h.1]
    exact ⟨WithTop.zero_ne_top, h3⟩

/-- Two finite measures on the line with the same mass are equal if they agree on the intervals
`(t, ∞)`. -/
private lemma ext_of_tails {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (huniv : μ₁ Set.univ = μ₂ Set.univ)
    (h : ∀ t, μ₁ (Set.Ioi t) = μ₂ (Set.Ioi t)) : μ₁ = μ₂ := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_compl measurableSet_Ioi (measure_ne_top _ _), huniv, h]

variable {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  {a : S} {X : Ω → CadlagPath S} {R : Measure (ℝ≥0 → S)}

/-- The first excursion is independent of the first holding time: this is the regeneration at the
fixed time `s` on the event that `X` has not left `a`. -/
private lemma measure_holding_inter (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {γ : Ω → ℝ≥0}
    (hγ : ∀ᵐ ω ∂P, 0 < γ ω ∧ Set.Ico 0 (γ ω) ⊆ (X ω).timesAt a ∧ γ ω ∉ (X ω).timesAt a ∧ (γ ω : ℝ≥0∞) < gapEnd ((X ω).timesAt a) (γ ω))
    {B : Set (CadlagPath S)} (hB : MeasurableSet B) (s : ℝ≥0) :
    P ({ω | s < γ ω} ∩ {ω | (X ω).nthLongExcursion a 0 0 ∈ B}) =
      P {ω | s < γ ω} * P {ω | (X ω).nthLongExcursion a 0 0 ∈ B} := by
  have hXm : Measurable X := measurable_path hX.adapted
  obtain ⟨hτ, hamb⟩ := Kallenberg.ambientSpace_const 𝓕 s
  let E : Set Ω := {ω | (X ω).1 s = a} ∩ ⋂ q : {q : ℚ // Real.toNNReal q ≤ s}, {ω | (X ω).1 (Real.toNNReal q.1) = a}
  have hEm : MeasurableSet[𝓕 s] E :=
    (hX.adapted s (measurableSet_singleton a)).inter
      (MeasurableSet.iInter fun q ↦ 𝓕.mono q.2 _ (hX.adapted _ (measurableSet_singleton a)))
  have hE : ∀ᵐ ω ∂P, ω ∈ E ↔ s < γ ω := by
    filter_upwards [hγ] with ω ⟨_, h1, h2, _⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨h1 ⟨bot_le, h⟩, Set.mem_iInter.2 fun q ↦ h1 ⟨bot_le, q.2.trans_lt h⟩⟩⟩
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with h3 | h3
    · exact h2 (h3 ▸ h.1)
    · refine h2 (timesAt_rightClosed (X ω) a _ ((nhdsGT_basis _).frequently_iff.2 fun u hu ↦ ?_))
      obtain ⟨q, _, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 (lt_min hu h3)
      exact ⟨Real.toNNReal q, ⟨hq1, hq2.trans_le (min_le_left _ _)⟩, Set.mem_iInter.1 h.2 ⟨q, hq2.le.trans (min_le_right _ _)⟩⟩
  have hreg := map_shift_restrict h𝓕 hX h0 hτ (E := E) (by rw [hamb]; exact hEm)
    (ae_of_all _ fun ω hω ↦ ⟨WithTop.coe_ne_top, hω.1⟩)
  let T : Set (CadlagPath S) := {x | x.nthLongExcursion a 0 0 ∈ B}
  have hprob : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have hT : NullMeasurableSet T (P.map X) :=
    (GapObservations.aemeasurable_nth (a := a) (X := id) (P := P.map X) aemeasurable_id 0 0).2.2.nullMeasurable hB
  have hEm' : MeasurableSet E := 𝓕.le s _ hEm
  have hshift : AEMeasurable (fun ω ↦ (X ω).shift s) (P.restrict E) := by
    have h1 : Measurable fun ω ↦ ((X ω).shift s).1 :=
      measurable_pi_iff.2 fun t ↦ (hX.adapted (t + s)).mono (𝓕.le _) le_rfl
    exact (Measurable.subtype_mk (p := IsCadlag) h1 (h := fun ω ↦ ((X ω).shift s).2)).aemeasurable
  have h1 : P ({ω | s < γ ω} ∩ X ⁻¹' T) = P ({ω | (X ω).shift s ∈ T} ∩ E) := by
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hE, hγ] with ω h1 ⟨h2, h3, _, h5⟩
    have h6 := nthLongGapStart_zero_eq h2 h3 h5
    have h7 : s < γ ω → ((X ω).shift s ∈ T ↔ X ω ∈ T) := fun h ↦ by
      change (((X ω).shift s).nthLongExcursion a 0 0 ∈ B) ↔ _
      rw [first_shift (h3 ⟨bot_le, h⟩) h.le h6]
      exact Iff.rfl
    exact ⟨fun h ↦ ⟨(h7 h.1).2 h.2, h1.2 h.1⟩, fun h ↦ ⟨h1.1 h.2, (h7 (h1.1 h.2)).1 h.1⟩⟩
  change P ({ω | s < γ ω} ∩ X ⁻¹' T) = P {ω | s < γ ω} * P (X ⁻¹' T)
  have hPE : P E = P {ω | s < γ ω} := measure_congr (eventuallyEqSet_iff.2 hE)
  rw [h1, ← hPE, ← Measure.map_apply₀ hXm.aemeasurable hT, ← Measure.restrict_apply' hEm',
    ← smul_eq_mul]
  refine Eq.trans ?_ (congrArg (fun μ : Measure (CadlagPath S) ↦ μ T) hreg)
  refine (Measure.map_apply₀ hshift ?_).symm
  have h2 : (P.restrict E).map (fun ω ↦ (X ω).shift s) = P E • P.map X := hreg
  rw [h2]
  exact hT.smul_measure _

/-- The first holding time, scaled to have rate `r`, and the first excursion have the product law.
-/
private lemma map_first_pair (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {γ : Ω → ℝ≥0}
    (hγ : ∀ᵐ ω ∂P, 0 < γ ω ∧ Set.Ico 0 (γ ω) ⊆ (X ω).timesAt a ∧ γ ω ∉ (X ω).timesAt a ∧ (γ ω : ℝ≥0∞) < gapEnd ((X ω).timesAt a) (γ ω))
    {α κ r : ℝ≥0} (htail : ∀ u : ℝ≥0, P {ω | u < γ ω} = ENNReal.ofReal (Real.exp (-(α * u)))) (hr : 0 < r) (hκ : 0 < κ)
    (hrκ : r * κ = α) (hW : Measurable fun ω ↦ (κ : ℝ) * StoppedMarks.wait a 0 0 (X ω))
    (hY : Measurable fun ω ↦ (X ω).nthLongExcursion a 0 0) :
    P.map (fun ω ↦ ((κ : ℝ) * StoppedMarks.wait a 0 0 (X ω), (X ω).nthLongExcursion a 0 0)) =
      (expMeasure r).prod (P.map fun ω ↦ (X ω).nthLongExcursion a 0 0) := by
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 hκ
  have hexp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr'
  have hYprob : IsProbabilityMeasure (P.map fun ω ↦ (X ω).nthLongExcursion a 0 0) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hwait : ∀ᵐ ω ∂P, StoppedMarks.wait a 0 0 (X ω) = γ ω := by
    filter_upwards [hγ] with ω ⟨h1, h2, _, h4⟩
    rw [StoppedMarks.wait, StoppedMarks.previousEnd, nthLongGapStart_zero_eq h1 h2 h4, ENNReal.coe_toReal, sub_zero]
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  have hmark : MeasurableSet {ω | (X ω).nthLongExcursion a 0 0 ∈ B} := hY hB
  have key : (P.restrict {ω | (X ω).nthLongExcursion a 0 0 ∈ B}).map (fun ω ↦ (κ : ℝ) * StoppedMarks.wait a 0 0 (X ω)) =
      P {ω | (X ω).nthLongExcursion a 0 0 ∈ B} • expMeasure r := by
    have hfin : IsFiniteMeasure (P {ω | (X ω).nthLongExcursion a 0 0 ∈ B} • expMeasure r) := Measure.smul_finite _ (measure_ne_top _ _)
    refine ext_of_tails ?_ fun t ↦ ?_
    · rw [Measure.map_apply hW MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
    · rw [Measure.map_apply hW measurableSet_Ioi, Measure.restrict_apply' hmark, Measure.smul_apply, smul_eq_mul]
      rcases le_or_gt 0 t with ht | ht
      · have h1 : P ((fun ω ↦ (κ : ℝ) * StoppedMarks.wait a 0 0 (X ω)) ⁻¹' Set.Ioi t ∩ {ω | (X ω).nthLongExcursion a 0 0 ∈ B}) =
            P ({ω | Real.toNNReal (t / κ) < γ ω} ∩ {ω | (X ω).nthLongExcursion a 0 0 ∈ B}) := by
          refine measure_congr (eventuallyEqSet_iff.2 ?_)
          filter_upwards [hwait] with ω h
          refine and_congr_left fun _ ↦ ?_
          change t < κ * StoppedMarks.wait a 0 0 (X ω) ↔ Real.toNNReal (t / κ) < γ ω
          rw [h, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg ht hκ'.le), div_lt_iff₀' hκ']
        have h2 : (α : ℝ) * (Real.toNNReal (t / κ) : ℝ≥0) = r * t := by
          rw [Real.coe_toNNReal _ (div_nonneg ht hκ'.le), ← hrκ, NNReal.coe_mul]
          field_simp
        rw [h1, measure_holding_inter h𝓕 hX h0 hγ hB, htail, Kallenberg.Internal.PointProcesses.expMeasure_Ioi_eq _ hr' ht, mul_comm, h2]
      · have h1 : P ((fun ω ↦ (κ : ℝ) * StoppedMarks.wait a 0 0 (X ω)) ⁻¹' Set.Ioi t ∩ {ω | (X ω).nthLongExcursion a 0 0 ∈ B}) =
            P {ω | (X ω).nthLongExcursion a 0 0 ∈ B} := by
          refine measure_congr (eventuallyEqSet_iff.2 ?_)
          filter_upwards [hwait] with ω h
          refine ⟨fun h2 ↦ h2.2, fun h2 ↦ ⟨?_, h2⟩⟩
          change t < κ * StoppedMarks.wait a 0 0 (X ω)
          rw [h]
          exact ht.trans_le (mul_nonneg hκ'.le (NNReal.coe_nonneg _))
        have h2 : expMeasure r (Set.Ioi t) = 1 := by
          rw [← Set.compl_Iic, prob_compl_eq_one_iff measurableSet_Iic, Kallenberg.Internal.PointProcesses.expMeasure_Iic_eq _ hr', ite_eq_right (not_le.2 ht)]
        rw [h1, h2, mul_one]
  have h1 := congrArg (fun μ : Measure ℝ ↦ μ A) key
  simp only [Measure.smul_apply, smul_eq_mul] at h1
  rw [Measure.map_apply hW hA, Measure.restrict_apply' hmark] at h1
  rw [Measure.map_apply (hW.prodMk hY) (hA.prod hB), Measure.prod_prod, Measure.map_apply hY hB, mul_comm]
  exact h1

/-! ### The local time -/

/-- [kallenberg2021], Theorem 29.11, existence, in the case where `X` stays at `a` for an
exponential time: for every excursion law `ν`, that is, for every normalization, a multiple of the
time spent at `a` is an excursion local time. -/
theorem HoldingClock.exists_of_holding {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
    {R : Measure (ℝ≥0 → S)} (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P)
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)} (hν : IsExcursionLaw a X ν P)
    (he : HasExponentialIntervals (fun ω ↦ (X ω).timesAt a) P) :
    ∃ (c : ℝ≥0) (L : ℝ≥0 → Ω → ℝ), IsExcursionLocalTime 𝓕 P a X ν c L := by
  have hcomplete : P.IsComplete := h𝓕.isComplete
  have hXm : Measurable X := measurable_path hX.adapted
  have hstd : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have hret := FiniteIntensity.ae_returnTime_pos_of_regenerativeSetCase h0 (Or.inr (Or.inr he))
  obtain ⟨α, γ, hα, hγ, htail⟩ := exists_first_holding h0 he
  have hfirst : ∀ᵐ ω ∂P, nthLongGapStart ((X ω).timesAt a) 0 0 = γ ω :=
    hγ.mono fun ω h ↦ nthLongGapStart_zero_eq h.1 h.2.1 h.2.2.2
  have hcrit : criticalExcursionLength a X P ≠ 0 := fun h ↦ by
    obtain ⟨ω, h1, h2⟩ := (((critical_zero_iff_const h0).1 h).and hγ).exists
    exact h2.2.2.1 (h1 _)
  have hκ0 : ¬ ∀ᵐ ω ∂P, (X ω).longExcursionCount a 0 = 0 := fun h ↦ by
    obtain ⟨ω, h1, h2⟩ := (h.and hfirst).exists
    have h3 := (GapRanks.nth_eq_coe_iff.1 h2).1
    rw [longExcursionCount_eq_encard, Set.encard_eq_zero] at h1
    rw [h1] at h3
    exact h3
  have hfin : IsFiniteMeasure ν := FiniteIntensity.isFiniteMeasure_of_ae_returnTime_pos h𝓕 hX h0 hν hret
  have hne := FiniteIntensity.measure_univ_ne_zero hν hcrit
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = ν Set.univ := ⟨_, ENNReal.coe_toNNReal (measure_ne_top ν _)⟩
  have hr0 : 0 < r := pos_iff_ne_zero.2 fun h ↦ hne (by rw [← hr, h, ENNReal.coe_zero])
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0, κ = α / r := ⟨_, rfl⟩
  have hκpos : 0 < κ := hκ ▸ div_pos hα hr0
  have hrκ : r * κ = α := by rw [hκ, mul_div_cancel₀ _ hr0.ne']
  have hloc := LastReturn.ae_locallyFinite h𝓕 hX h0 (h := 0) (Or.inr hret)
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ (κ : ℝ) * (lebesgueNNReal ((X ω).timesAt a ∩ Set.Iic t)).toReal
  have hpath (ω : Ω) := occupation_path ((X ω).timesAt a) κ
  refine ⟨κ⁻¹, L, fun t ↦ ?_, .of_forall fun ω ↦ (hpath ω).1, .of_forall fun ω ↦ (hpath ω).2.1, .of_forall fun ω ↦ (hpath ω).2.2.1, ?_, ?_, ?_⟩
  · exact ((measurable_lebesgueNNReal_inter_Iic (Kallenberg.isRegenerativeSet_of_isRegenerativeAt h𝓕 hX h0) t).ennreal_toReal).const_mul _
  · -- the support
    have hsupp : ∀ᵐ ω ∂P, (lebesgueNNReal.restrict ((X ω).timesAt a)).support = closure ((X ω).timesAt a) := by
      rcases (Kallenberg.xor_isNowhereDense_and_isolated_and_lebesgueNNReal_of_isRegenerativeAt h𝓕 hX h0).2.2 with ⟨h1, -⟩ | ⟨h1, -⟩
      · exfalso
        obtain ⟨ω, h2, h3⟩ := (h1.and hγ).exists
        have h4 := measure_mono_null h3.2.1 h2
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ENNReal.coe_zero, tsub_zero, ENNReal.coe_eq_zero] at h4
        exact h3.1.ne' h4
      · exact h1
    filter_upwards [hsupp] with ω h
    change (pathMeasure fun t ↦ (κ : ℝ) * (lebesgueNNReal ((X ω).timesAt a ∩ Set.Iic t)).toReal).support = _
    rw [(hpath ω).2.2.2, ← h]
    ext t
    simp only [Measure.mem_support_iff_forall, Measure.smul_apply, smul_eq_mul, pos_iff_ne_zero, ne_eq, mul_eq_zero, ENNReal.coe_eq_zero,
      hκpos.ne', false_or]
  · -- the time spent at `a`
    refine .of_forall fun ω t ↦ ?_
    change _ = ENNReal.ofReal (((κ⁻¹ : ℝ≥0) : ℝ) * ((κ : ℝ) * (lebesgueNNReal ((X ω).timesAt a ∩ Set.Iic t)).toReal))
    rw [NNReal.coe_inv, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 hκpos.ne'), ENNReal.ofReal_toReal (occupation_ne_top _ _)]
  · -- the point process
    have hY : Measurable fun ω ↦ (X ω).nthLongExcursion a 0 0 := FiniteIntensity.measurable_first_zero h𝓕 hX
    have hw : Measurable fun ω ↦ StoppedMarks.wait a 0 0 (X ω) := by
      have h1 : Measurable fun ω ↦ nthLongGapStart ((X ω).timesAt a) 0 0 :=
        aemeasurable_iff_measurable.1 (GapObservations.aemeasurable_nth (a := a) (P := P) hXm.aemeasurable 0 0).1
      exact h1.ennreal_toReal.sub measurable_const
    have hpair := map_first_pair h𝓕 hX h0 hγ htail hr0 hκpos hrκ (hw.const_mul _) hY
    have hρ := FiniteIntensity.map_first_zero_eq_cond h𝓕 hX h0 hν hcrit hret
    have hρprob : IsProbabilityMeasure (cond ν Set.univ) := cond_isProbabilityMeasure hne
    rw [hρ] at hpair
    obtain ⟨Ω', mΩ', P', π, Y, hP', hπ, hsurj, hYm, hindep, hident, heq⟩ := StoppedMarks.exists_pairs h𝓕 hX h0 (Or.inr hret) hκ0
    let G : ℝ × CadlagPath S → ℝ × CadlagPath S := fun p ↦ ((κ : ℝ) * p.1, p.2)
    have hG : Measurable G := (measurable_fst.const_mul _).prodMk measurable_snd
    let W : ℕ → Ω' → ℝ × CadlagPath S := fun n ω ↦ G (Y n ω)
    have hW : ∀ n, HasLaw (W n) ((expMeasure r).prod (cond ν Set.univ)) P' := by
      intro n
      refine ⟨(hG.comp (hYm n)).aemeasurable, ?_⟩
      have h1 : P'.map (W n) = P'.map (W 0) := by
        have h2 := congrArg (Measure.map G) (hident n)
        rwa [Measure.map_map hG (hYm n), Measure.map_map hG (hYm 0)] at h2
      rw [h1, ← hpair, ← hπ.map_eq, Measure.map_map ((hw.const_mul _).prodMk hY) hπ.measurable]
      refine Measure.map_congr ?_
      filter_upwards [heq] with ω h2
      obtain ⟨h3, h4⟩ := (h2 0).2 ((h2 0).1.2 fun j hj ↦ absurd hj (Nat.not_lt_zero j))
      change ((κ : ℝ) * (Y 0 ω).1, (Y 0 ω).2) = ((κ : ℝ) * StoppedMarks.wait a 0 0 (X (π ω)), (X (π ω)).nthLongExcursion a 0 0)
      rw [h3, h4]
    obtain ⟨hpois, harr⟩ := poisson_points hr0 (fun n ↦ hG.comp (hYm n)) (hindep.comp (fun _ ↦ G) fun _ ↦ hG) hW
    have hνr : ν = r • cond ν Set.univ := by
      rw [ProbabilityTheory.cond, Measure.restrict_univ, ← Measure.coe_nnreal_smul, smul_smul, hr, ENNReal.mul_inv_cancel hne (measure_ne_top _ _),
        one_smul]
    have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    have hint : (r • lebesgueNNReal).prod (cond ν Set.univ) = lebesgueNNReal.prod ν := by
      rw [Measure.prod_smul_left]
      conv_rhs => rw [hνr]
      exact (Measure.prod_smul_right r).symm
    refine ⟨Ω', mΩ', P', π, fun ω ↦ points fun i ↦ W i ω, hπ, hsurj, inferInstance, hint ▸ hpois, ?_⟩
    filter_upwards [heq, harr, hπ.quasiMeasurePreserving.ae hloc, hπ.quasiMeasurePreserving.ae h0] with ω h1 h2 h3 h4
    have hcount (n : ℕ) : nthLongGapStart ((X (π ω)).timesAt a) 0 n ≠ ⊤ ↔ (n : ℕ∞) < (X (π ω)).longExcursionCount a 0 := by
      rw [GapRanks.nth_ne_top_iff h3, longExcursionCount_eq_encard]
    refine restrict_points_eq (l := fun t ↦ L t (π ω)) h3 (fun n s hs ↦ ?_) h2.1 fun n hn ↦ ?_
    · have h5 : (n : ℕ∞) < (X (π ω)).longExcursionCount a 0 := (hcount n).1 (by rw [hs]; exact ENNReal.coe_ne_top)
      constructor
      · change (∑ i ∈ Finset.range (n + 1), (κ : ℝ) * (Y i ω).1).toNNReal =
          ((κ : ℝ) * (lebesgueNNReal ((X (π ω)).timesAt a ∩ Set.Iic s)).toReal).toNNReal
        rw [occupation_nth h3 h4 n s hs, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have h6 : (i : ℕ∞) < (X (π ω)).longExcursionCount a 0 :=
          lt_of_le_of_lt (Nat.cast_le.2 (Nat.le_of_lt_succ (Finset.mem_range.1 hi))) h5
        rw [((h1 i).2 h6).1]
      · change (Y n ω).2 = _
        rw [← ((h1 n).2 h5).2, CadlagPath.nthLongExcursion, hs, ENNReal.toNNReal_coe]
    · classical
      have h5 : ∃ j, j < n ∧ (Y j ω).2.excursionLength a = ⊤ := by
        by_contra! h6
        exact (hcount n).2 ((h1 n).1.2 h6) hn
      obtain ⟨h6, h7⟩ := Nat.find_spec h5
      have h8 : ((Nat.find h5 : ℕ) : ℕ∞) < (X (π ω)).longExcursionCount a 0 :=
        (h1 _).1.2 fun j hj htop ↦ Nat.find_min h5 hj ⟨hj.trans h6, htop⟩
      obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ≥0∞) = nthLongGapStart ((X (π ω)).timesAt a) 0 (Nat.find h5) :=
        ⟨_, ENNReal.coe_toNNReal ((hcount _).2 h8)⟩
      refine ⟨Nat.find h5, h6, s, hs.symm, fun t ↦ ?_⟩
      have h9 := (excursionFrom_mem_excursionPaths (GapRanks.nth_eq_coe_iff.1 hs.symm).1.1).2
      have h10 : (X (π ω)).nthLongExcursion a 0 (Nat.find h5) = (X (π ω)).excursionFrom a s := by
        rw [CadlagPath.nthLongExcursion, ← hs, ENNReal.toNNReal_coe]
      rw [← h10, ((h1 _).2 h8).2, h7, add_top] at h9
      rcases le_total t s with hts | hts
      · exact (hpath (π ω)).2.1 hts
      · refine le_of_eq ?_
        change (κ : ℝ) * (lebesgueNNReal ((X (π ω)).timesAt a ∩ Set.Iic t)).toReal = κ * (lebesgueNNReal ((X (π ω)).timesAt a ∩ Set.Iic s)).toReal
        rw [occupation_gap hts (h9 ▸ le_top)]

end Law

end Kallenberg.Internal.LocalTime
