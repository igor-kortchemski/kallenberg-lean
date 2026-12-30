/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
public import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.ErgodicTheory.ShiftInvariance
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Auxiliary results: Continuous trace across flat clock intervals

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`.

Let `σ` be the right-continuous inverse of the clock `A_s = ∫ L_s^y ν(dy)` of a path `w`, for a
measure `ν` that charges exactly the closure of an interval `I`. The inverse can jump, across the
excursions of `w` outside the closure, but `w` takes the same value at both ends of a jump: the
time-changed path `w ∘ σ` is continuous, with values in the closure of `I`. It is realized as a
measurable function of `w`, with values in the space of continuous paths of the extended line. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

namespace TraceContinuity

variable {I : Set ℝ} {W : Kernel ℝ (ContinuousPath ℝ)} {ν : Measure ℝ} {x : ℝ}

/-! ### Flat intervals of the clock -/

/-- The clock `A_s = ∫ L_s^y ν(dy)` is additive: `A_{s+t} = A_s + A_t ∘ θ_s`, on a path with a
continuous occupation density. -/
theorem levelClock_add (ν : Measure ℝ) {w : ContinuousPath ℝ} (hw : IsOccGood w) (s t : ℝ≥0) :
    levelClock ν occDensity (s + t) w = levelClock ν occDensity s w + levelClock ν occDensity t (w.shift s) := by
  unfold levelClock
  rw [← lintegral_add_left (continuous_occDensity_spatial hw s).measurable.ennreal_ofReal]
  refine lintegral_congr fun y ↦ ?_
  rw [occDensity_add hw, ENNReal.ofReal_add (occDensity_nonneg _ _ _) (occDensity_nonneg _ _ _)]

/-- If the clock vanishes at the time `t`, then the occupation density at the time `t` vanishes on
the closure of `I`. -/
private theorem occDensity_eq_zero (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w) {t : ℝ≥0}
    (h0 : levelClock ν occDensity t w = 0) {y : ℝ} (hy : y ∈ closure I) : occDensity y t w = 0 := by
  by_contra hne
  have hpos : 0 < occDensity y t w := lt_of_le_of_ne (occDensity_nonneg _ _ _) (Ne.symm hne)
  have hcont := continuous_occDensity_spatial hw t
  have hae := (lintegral_eq_zero_iff hcont.measurable.ennreal_ofReal).1 h0
  have hU : {z : ℝ | 0 < occDensity z t w} ∈ 𝓝 y := (isOpen_lt continuous_const hcont).mem_nhds hpos
  refine ((SpeedSupport.facts h).2.2.2.2 y hy _ hU).ne' (measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hae))
  change ¬ ENNReal.ofReal (occDensity z t w) = 0
  exact (ENNReal.ofReal_pos.2 hz).ne'

/-- An open set visited strictly before the time `t` has positive occupation measure at the time
`t`. -/
private theorem occ_pos (w : ContinuousPath ℝ) {t u : ℝ≥0} (hut : u < t) {U : Set ℝ} (hU : IsOpen U) (hu : w.1 u ∈ U) :
    0 < occ w t U := by
  have hmem : w.1 ⁻¹' U ∩ Set.Iio t ∈ 𝓝 u := inter_mem ((hU.preimage w.2).mem_nhds hu) (Iio_mem_nhds hut)
  obtain ⟨v, huv, hv⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨t, hut⟩
  rw [occ, Measure.map_apply w.2.measurable hU.measurableSet, Measure.restrict_apply (w.2.measurable hU.measurableSet)]
  have hpos : 0 < lebesgueNNReal (Set.Ico u v) := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
    exact tsub_pos_of_lt (ENNReal.coe_lt_coe.2 huv)
  exact hpos.trans_le (measure_mono fun r hr ↦ ⟨(hv hr).1, (hv hr).2.le⟩)

/-- If the clock vanishes at the time `t` and the path is in the closure of `I` at the times `0` and
`t`, then its values at these two times are equal: otherwise the path would spend a positive time in
an interval contained in the closure. -/
private theorem eval_eq (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w) {t : ℝ≥0}
    (h0 : levelClock ν occDensity t w = 0) (ha : w.1 0 ∈ closure I) (hb : w.1 t ∈ closure I) : w.1 0 = w.1 t := by
  by_contra hne
  have hlt : min (w.1 0) (w.1 t) < max (w.1 0) (w.1 t) := min_lt_max.2 hne
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  obtain ⟨u, hu, huc⟩ := intermediate_value_uIcc (a := (0 : ℝ≥0)) (b := t) w.2.continuousOn ⟨hc1.le, hc2.le⟩
  have hut : u ≤ t := by
    rw [Set.uIcc_of_le zero_le] at hu
    exact hu.2
  have hut' : u ≠ t := by
    rintro rfl
    rcases le_total (w.1 0) (w.1 u) with hle | hle
    · rw [max_eq_right hle, ← huc] at hc2
      exact lt_irrefl _ hc2
    · rw [min_eq_right hle, ← huc] at hc1
      exact lt_irrefl _ hc1
  have hsub : Set.Ioo (min (w.1 0) (w.1 t)) (max (w.1 0) (w.1 t)) ⊆ closure I := by
    refine Set.Ioo_subset_Icc_self.trans ?_
    exact (h.1.convex (𝕜 := ℝ)).closure.ordConnected.uIcc_subset ha hb
  have hmem : w.1 u ∈ Set.Ioo (min (w.1 0) (w.1 t)) (max (w.1 0) (w.1 t)) := by
    rw [huc]
    exact ⟨hc1, hc2⟩
  have hpos := occ_pos w (lt_of_le_of_ne hut hut') isOpen_Ioo hmem
  refine hpos.ne' ?_
  rw [((isOccGood_iff w).1 hw).2.2 t, withDensity_apply _ measurableSet_Ioo]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans lintegral_zero
  simp only [occDensity_eq_zero h hw h0 (hsub hy), ENNReal.ofReal_zero]

private theorem flat_of_le (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w) {s r : ℝ≥0} (hsr : s ≤ r)
    (hs : w.1 s ∈ closure I) (hr : w.1 r ∈ closure I) (he : levelClock ν occDensity s w = levelClock ν occDensity r w)
    (hf : levelClock ν occDensity s w < ∞) : w.1 s = w.1 r := by
  obtain ⟨t, rfl⟩ := exists_add_of_le hsr
  rw [levelClock_add ν hw] at he
  have h0 : levelClock ν occDensity t (w.shift s) = 0 :=
    (ENNReal.add_right_inj hf.ne).1 (he.symm.trans (add_zero _).symm)
  have e0 : (w.shift s).1 0 = w.1 s := congrArg w.1 (zero_add s)
  have e1 : (w.shift s).1 t = w.1 (s + t) := congrArg w.1 (add_comm t s)
  rw [← e0, ← e1]
  exact eval_eq h (isOccGood_shift hw s) h0 (e0.symm ▸ hs) (e1.symm ▸ hr)

/-- If the clock `A_s = ∫ L_s^y ν(dy)` takes the same finite value at two times at which the path is
in the closure of `I`, then the path has the same value at these two times. -/
theorem flat (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w) {s r : ℝ≥0} (hs : w.1 s ∈ closure I)
    (hr : w.1 r ∈ closure I) (he : levelClock ν occDensity s w = levelClock ν occDensity r w)
    (hf : levelClock ν occDensity s w < ∞) : w.1 s = w.1 r := by
  rcases le_total s r with hsr | hrs
  · exact flat_of_le h hw hsr hs hr he hf
  · exact (flat_of_le h hw hrs hr hs he.symm (he ▸ hf)).symm

/-! ### The path at the times of the inverse clock -/

/-- At a finite time of the inverse clock, the path is in the closure of `I`: elsewhere the clock is
locally constant. -/
theorem mem_closure (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w) {s t : ℝ≥0}
    (hs : ClockInverse.inv ν t w = s) : w.1 s ∈ closure I := by
  by_contra hn
  obtain ⟨v, hsv, hv⟩ := exists_Ico_subset_of_mem_nhds
    ((isClosed_closure.isOpen_compl.preimage w.2).mem_nhds hn) ⟨s + 1, lt_add_one s⟩
  obtain ⟨r, hsr, hrv⟩ := exists_between hsv
  obtain ⟨d, rfl⟩ := exists_add_of_le hsr.le
  obtain ⟨hle, -, hgt⟩ := ClockGrowth.cut ν hw hs
  refine (hgt _ hsr).not_ge ?_
  have h0 : levelClock ν occDensity d (w.shift s) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hI : ∀ᵐ y ∂ν, y ∈ closure I := ae_iff.2 h.2.2.1
    filter_upwards [hI] with y hy
    rw [occDensity_eq_zero_of_not_mem_image (isOccGood_shift hw s), ENNReal.ofReal_zero]
    rintro ⟨u, hu, rfl⟩
    exact hv ⟨le_add_self, (add_comm u s ▸ add_le_add_right hu s : u + s ≤ s + d).trans_lt hrv⟩ hy
  rw [levelClock_add ν hw, h0, add_zero]
  exact hle

/-- On a path with a continuous occupation density, for which the inverse clock is finite at all
levels, the time-changed path is continuous. -/
theorem continuous_eval (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hf : ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤) : Continuous fun t : ℝ≥0 ↦ w.1 ((ClockInverse.inv ν t w).untopD 0) := by
  have hex : ∀ t : ℝ≥0, ∃ s : ℝ≥0, ClockInverse.inv ν t w = s := fun t ↦
    (WithTop.ne_top_iff_exists.1 (hf t).ne).imp fun _ hs ↦ hs.symm
  choose σ hσ using hex
  have hfun : (fun t : ℝ≥0 ↦ w.1 ((ClockInverse.inv ν t w).untopD 0)) = fun t ↦ w.1 (σ t) := by
    funext t
    rw [hσ, WithTop.untopD_coe]
  rw [hfun]
  have hmono : Monotone σ := fun a b hab ↦ by
    have := ClockInverse.mono ν w hab
    simp only [hσ] at this
    exact WithTop.coe_le_coe.1 this
  have hcut (t : ℝ≥0) := ClockGrowth.cut ν hw (hσ t)
  refine continuous_iff_continuousAt.2 fun t ↦ continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · -- the left limit of the inverse clock and its value bound a flat interval of the clock
    rcases eq_or_ne t 0 with rfl | ht
    · have : Set.Iio (0 : ℝ≥0) = ∅ := Set.Iio_eq_empty_iff.2 isMin_bot
      rw [this, ContinuousWithinAt, nhdsWithin_empty]
      exact tendsto_bot
    have ht0 : 0 < t := pos_iff_ne_zero.2 ht
    set l : ℝ≥0 := sSup (σ '' Set.Iio t) with hl
    have hlim : Tendsto σ (𝓝[<] t) (𝓝 l) := hmono.tendsto_nhdsLT t
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hbdd : BddAbove (σ '' Set.Iio t) := hmono.map_bddAbove bddAbove_Iio
    have hle : l ≤ σ t := csSup_le ⟨σ 0, 0, ht0, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmono (le_of_lt hu))
    have hwl : Tendsto (fun u ↦ w.1 (σ u)) (𝓝[<] t) (𝓝 (w.1 l)) := (w.2.tendsto l).comp hlim
    suffices heq : w.1 l = w.1 (σ t) by
      rw [ContinuousWithinAt, ← heq]
      exact hwl
    have hlI : w.1 l ∈ closure I :=
      isClosed_closure.mem_of_tendsto hwl (Eventually.of_forall fun u ↦ mem_closure h hw (hσ u))
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq]
    -- on `(l, σ t]` the clock is equal to `t`
    have hflat : ∀ r ∈ Set.Ioc l (σ t), levelClock ν occDensity r w = t := by
      intro r hr
      refine le_antisymm ((ClockGrowth.levelClock_mono ν hw hr.2).trans (hcut t).1) (ENNReal.le_of_forall_nnreal_lt fun u hu ↦ ?_)
      have hut : u < t := ENNReal.coe_lt_coe.1 hu
      exact ((hcut u).2.2 r ((le_csSup hbdd ⟨u, hut, rfl⟩).trans_lt hr.1)).le
    have hfin : levelClock ν occDensity (σ t) w < ∞ := (hcut t).1.trans_lt ENNReal.coe_lt_top
    have hlclock : levelClock ν occDensity l w = t := by
      have hc := (ClockGrowth.regular ν hw).2.2.2 (σ t) hfin l hle
      have hc' : Tendsto (fun r ↦ levelClock ν occDensity r w) (𝓝[Set.Ioc l (σ t)] l) (𝓝 (levelClock ν occDensity l w)) :=
        hc.mono_left (nhdsWithin_mono _ fun r hr ↦ hr.2)
      have hnb : (𝓝[Set.Ioc l (σ t)] l).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT hlt]
        exact nhdsGT_neBot_of_exists_gt ⟨σ t, hlt⟩
      exact tendsto_nhds_unique hc' (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hflat r hr).symm))
    refine flat h hw hlI (mem_closure h hw (hσ t)) (hlclock.trans (hflat _ ⟨hlt, le_rfl⟩).symm) ?_
    rw [hlclock]
    exact ENNReal.coe_lt_top
  · -- the inverse clock is right-continuous
    refine (w.2.tendsto (σ t)).comp (tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩)
    · exact eventually_nhdsWithin_of_forall fun u hu ↦ ha.trans_le (hmono (le_of_lt hu))
    · obtain ⟨r, htr, hra⟩ := exists_between ha
      obtain ⟨c, htc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ((hcut t).2.2 r htr)
      filter_upwards [Ioo_mem_nhdsGT (ENNReal.coe_lt_coe.1 htc)] with u hu
      refine lt_of_le_of_lt (le_of_not_gt fun hlt ↦ ?_) hra
      exact ((hcut u).2.1 r hlt).not_gt ((ENNReal.coe_lt_coe.2 hu.2).trans hc)

/-! ### The measurable version of the time-changed path -/

/-- The time-changed path `t ↦ w (σ_t)`, where `σ` is the inverse of the clock `∫ L_s^y ν(dy)` of
the path `w`, as a continuous path in the extended line: the continuous path which has these values
at the rational times, and the path `0` if there is none. -/
noncomputable def changed (ν : Measure ℝ) : ContinuousPath ℝ → ContinuousPath EReal := fun w ↦
  Function.extend (fun (u : ContinuousPath EReal) (q : ℚ≥0) ↦ u.1 (q : ℝ≥0)) id (fun _ ↦ ⟨fun _ ↦ 0, continuous_const⟩)
    fun q : ℚ≥0 ↦ (w.1 ((ClockInverse.inv ν (q : ℝ≥0) w).untopD 0) : EReal)

/-- The nonnegative rational numbers are dense in the nonnegative real numbers. -/
private theorem denseRange_nnratCast : DenseRange ((↑) : ℚ≥0 → ℝ≥0) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
  have hq : 0 ≤ q := by exact_mod_cast a.2.trans haq.le
  lift q to ℚ≥0 using hq
  exact ⟨q, ⟨q, rfl⟩, by rw [← NNReal.coe_lt_coe]; exact_mod_cast haq, by rw [← NNReal.coe_lt_coe]; exact_mod_cast hqb⟩

/-- A continuous path is determined by its values at the rational times. -/
private theorem injective_eval : Function.Injective fun (u : ContinuousPath EReal) (q : ℚ≥0) ↦ u.1 (q : ℝ≥0) := fun u v huv ↦
  Subtype.ext (denseRange_nnratCast.equalizer u.2 v.2 huv)

/-- The time-changed path is a measurable function of the path, for every measure `ν`. -/
theorem meas (ν : Measure ℝ) : Measurable (changed ν) := by
  have hstd : StandardBorelSpace (ContinuousPath EReal) := (standardBorelSpace_continuousPath_and_cadlagPath (S := EReal)).1
  have hm : Measurable fun (u : ContinuousPath EReal) (q : ℚ≥0) ↦ u.1 (q : ℝ≥0) :=
    measurable_pi_iff.2 fun q ↦ (measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe
  refine ((hm.measurableEmbedding injective_eval).measurable_extend measurable_id measurable_const).comp
    (measurable_pi_iff.2 fun q ↦ ?_)
  exact measurable_coe_real_ereal.comp
    (measurable_continuousPath_eval_time ((ClockInverse.stop ν (q : ℝ≥0)).measurable'.untopD 0))

/-- The values of the time-changed path, on every path with a continuous occupation density for
which the inverse clock is finite at all levels. -/
theorem changed_apply (h : SpeedSupport.Base I ν) {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hf : ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤) (t : ℝ≥0) :
    (changed ν w).1 t = (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal) := by
  let u : ContinuousPath EReal :=
    ⟨fun t ↦ (w.1 ((ClockInverse.inv ν t w).untopD 0) : EReal), continuous_coe_real_ereal.comp (continuous_eval h hw hf)⟩
  have hu : changed ν w = u := injective_eval.extend_apply id _ u
  rw [hu]

/-- For a measure `ν` that is carried by the closure of the interval `I`, and is positive and finite
on the segments of its interior, and for a Brownian motion started at a point `x` of this closure:
almost surely the path `changed ν w` starts at `x`, it is the time-changed path at all times, and
the path is in the closure of `I` at all times of the inverse clock. -/
theorem paths (h : SpeedSupport.Base I ν) (hW : IsRealBrownianFamily W) (hx : x ∈ closure I) :
    ∀ᵐ w ∂W x, (changed ν w).1 0 = x ∧
      (∀ t, (changed ν w).1 t = (clockChangedProcess (levelClock ν occDensity) (fun s v ↦ v.1 s) t w : EReal)) ∧
      (∀ t, w.1 ((ClockInverse.inv ν t w).untopD 0) ∈ closure I) := by
  filter_upwards [Internal.LocalTime.ae_isOccGood hW x, ClockGrowth.finite hW (SpeedSupport.facts h).2.1 x,
    (isTranslationFamily_of_isRealBrownianFamily hW).ae_eval_zero x] with w hw hf h0
  have hmem (t : ℝ≥0) : w.1 ((ClockInverse.inv ν t w).untopD 0) ∈ closure I := by
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hf t).ne
    rw [← hs, WithTop.untopD_coe]
    exact mem_closure h hw hs.symm
  refine ⟨?_, fun t ↦ ?_, hmem⟩
  · rw [changed_apply h hw hf, EReal.coe_eq_coe_iff, ← h0]
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (hf 0).ne
    have hs0 : levelClock ν occDensity s w = 0 := by
      have := (ClockGrowth.cut ν hw hs.symm).1
      rwa [ENNReal.coe_zero, nonpos_iff_eq_zero] at this
    have hms := hmem 0
    rw [← hs, WithTop.untopD_coe] at hms ⊢
    refine flat h hw hms (h0.symm ▸ hx) (hs0.trans (ClockGrowth.levelClock_zero ν w).symm) ?_
    rw [hs0]
    exact ENNReal.zero_lt_top
  · rw [changed_apply h hw hf, ClockInverse.eq ν hw, clockChangedProcess]

end TraceContinuity

end Kallenberg.Internal.OneDimensionalDiffusions
