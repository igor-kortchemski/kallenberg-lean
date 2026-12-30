/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.DiffuseTimes

import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Feller.Characteristics
import Kallenberg.Internal.LevyProcesses.IndependentIncrements
import Kallenberg.Internal.Brownian.FutureIncrements
import Kallenberg.Internal.Brownian.Suprema
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.Bornology
import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability

/-! # Auxiliary results: Exclude two maximizing times across a rational gap

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ArcsineLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open Kallenberg.Internal.Brownian
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.UniquePeak

/-! ### Deterministic facts about càdlàg paths -/

/-- A càdlàg path maps `[0, 1]` to a bounded-above set. -/
private lemma bddAbove_image_Iic_one {w : ℝ≥0 → ℝ} (hw : IsCadlag w) :
    BddAbove (w '' Set.Iic (1 : ℝ≥0)) := by
  have h := (isBounded_image_of_isCadlag_of_isCompact hw
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1))).bddAbove
  have hIic : Set.Iic (1 : ℝ≥0) = Set.Icc (0 : ℝ≥0) 1 := by
    ext x
    simp
  rwa [hIic]

/-- Every value of a càdlàg path on `[a, a + l]` is bounded by `supOn a l`. -/
private lemma supOn_le_of_mem_Icc {w : ℝ≥0 → ℝ} (hw : IsCadlag w) (a l : ℝ≥0) {t : ℝ≥0}
    (ht : t ∈ Set.Icc a (a + l)) : w t ≤ supOn a l w := by
  have hBdd : BddAbove (range fun n : ℕ ↦
      w (a + min l (TopologicalSpace.denseSeq ℝ≥0 n))) := by
    have hb := (isBounded_image_of_isCadlag_of_isCompact hw
      (isCompact_Icc (a := a) (b := a + l))).bddAbove
    refine hb.mono ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨a + min l (TopologicalSpace.denseSeq ℝ≥0 n),
      ⟨le_add_of_nonneg_right zero_le, add_le_add_right (min_le_left _ _) a⟩, rfl⟩
  have hmain : ∀ x : ℝ≥0, w (a + min l x) ≤ supOn a l w := by
    intro x
    by_cases hxl : x < l
    · have hmin : min l x = x := min_eq_right hxl.le
      rw [hmin]
      by_contra hle
      have hle' : supOn a l w < w (a + x) := lt_of_not_ge hle
      have hmem : {y : ℝ≥0 | supOn a l w < w y} ∈ 𝓝[>] (a + x) :=
        (hw.isRightContinuous (a + x)) (Ioi_mem_nhds hle')
      obtain ⟨u, hau, hsub⟩ :=
        (mem_nhdsGT_iff_exists_Ioo_subset' (show a + x < a + x + 1 from lt_add_one _)).1 hmem
      have hx : x < u - a := lt_tsub_iff_left.2 hau
      have hxm : x < min l (u - a) := lt_min hxl hx
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
        isOpen_Ioo (Set.nonempty_Ioo.2 hxm)
      have hzn : TopologicalSpace.denseSeq ℝ≥0 n < l :=
        lt_of_lt_of_le hn.2 (min_le_left _ _)
      have hzmin : min l (TopologicalSpace.denseSeq ℝ≥0 n) =
          TopologicalSpace.denseSeq ℝ≥0 n := min_eq_right hzn.le
      have hzlt : TopologicalSpace.denseSeq ℝ≥0 n < u - a :=
        lt_of_lt_of_le hn.2 (min_le_right _ _)
      have hltu : a + TopologicalSpace.denseSeq ℝ≥0 n < u := by
        rw [← lt_tsub_iff_left]
        exact hzlt
      have hgt : a + x < a + TopologicalSpace.denseSeq ℝ≥0 n :=
        add_lt_add_right hn.1 a
      have hSlt : supOn a l w < w (a + TopologicalSpace.denseSeq ℝ≥0 n) :=
        hsub ⟨hgt, hltu⟩
      have hleS : w (a + min l (TopologicalSpace.denseSeq ℝ≥0 n)) ≤ supOn a l w :=
        le_ciSup hBdd n
      rw [hzmin] at hleS
      exact (not_lt_of_ge hleS) hSlt
    · have hxl' : l ≤ x := le_of_not_gt hxl
      have hmin : min l x = l := min_eq_left hxl'
      rw [hmin]
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
        isOpen_Ioi ⟨l + 1, lt_add_one l⟩
      have hzn : min l (TopologicalSpace.denseSeq ℝ≥0 n) = l := min_eq_left hn.le
      have hleS : w (a + min l (TopologicalSpace.denseSeq ℝ≥0 n)) ≤ supOn a l w :=
        le_ciSup hBdd n
      rw [hzn] at hleS
      exact hleS
  have hmin : min l (t - a) = t - a := by
    refine min_eq_right ?_
    exact tsub_le_iff_left.2 ht.2
  have h := hmain (t - a)
  rwa [hmin, add_tsub_cancel_of_le ht.1] at h

/-- Every value of a càdlàg path on `[0, a]` is bounded by `supOn 0 a`. -/
private lemma supOn_zero_le_of_mem_Icc {w : ℝ≥0 → ℝ} (hw : IsCadlag w) (a : ℝ≥0) {t : ℝ≥0}
    (ht : t ∈ Set.Icc (0 : ℝ≥0) a) : w t ≤ supOn 0 a w := by
  simpa using supOn_le_of_mem_Icc hw 0 a (by simpa using ht)

/-- If a càdlàg path attains or approaches from the left the maximum over `[0, 1]` at a time
`s < a`, then its `supOn 0 a` is that maximum. -/
private lemma supOn_eq_max_of_peak_lt {w : ℝ≥0 → ℝ} (hw : IsCadlag w) {s a : ℝ≥0}
    (hsa : s < a) (ha1 : a ≤ 1)
    (hpeak : max (w s) (Function.leftLim w s) = ⨆ u : Set.Iic (1 : ℝ≥0), w u) :
    supOn 0 a w = ⨆ u : Set.Iic (1 : ℝ≥0), w u := by
  have hbdd := bddAbove_image_Iic_one hw
  have hH_le : supOn 0 a w ≤ ⨆ u : Set.Iic (1 : ℝ≥0), w u := by
    refine ciSup_le fun n ↦ ?_
    have ht : 0 + min a (TopologicalSpace.denseSeq ℝ≥0 n) ∈ Set.Iic (1 : ℝ≥0) := by
      simp only [zero_add, Set.mem_Iic]
      exact (min_le_left _ _).trans ha1
    exact le_ciSup_set hbdd ht
  refine le_antisymm hH_le ?_
  have hws_le : w s ≤ ⨆ u : Set.Iic (1 : ℝ≥0), w u := by
    rw [← hpeak]
    exact le_max_left _ _
  rcases eq_or_lt_of_le hws_le with hws | hws_lt
  · have hmem : s ∈ Set.Icc (0 : ℝ≥0) a := ⟨zero_le, hsa.le⟩
    rw [← hws]
    exact supOn_zero_le_of_mem_Icc hw a hmem
  · have hleft : Function.leftLim w s = ⨆ u : Set.Iic (1 : ℝ≥0), w u := by
      rcases le_total (w s) (Function.leftLim w s) with h | h
      · have hmax_eq : max (w s) (Function.leftLim w s) = Function.leftLim w s :=
          max_eq_right h
        rw [hpeak] at hmax_eq
        exact hmax_eq.symm
      · have hmax_eq : max (w s) (Function.leftLim w s) = w s := max_eq_left h
        rw [hpeak] at hmax_eq
        linarith
    rcases eq_or_ne s 0 with rfl | hsne
    · have hw0 : w 0 = Function.leftLim w 0 := by
        have := pathJump_zero_eq w
        rw [pathJump] at this
        exact sub_eq_zero.1 this
      have hmem : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) a := ⟨le_rfl, zero_le⟩
      rw [← hleft, ← hw0]
      exact supOn_zero_le_of_mem_Icc hw a hmem
    · have hspos : 0 < s := pos_iff_ne_zero.2 hsne
      have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_pos hspos
      have hev : ∀ᶠ u in 𝓝[<] s, w u ≤ supOn 0 a w := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsa)] with u hu
        exact supOn_zero_le_of_mem_Icc hw a ⟨zero_le, hu.le⟩
      have hlim := le_of_tendsto (hw.tendsto_nhdsLT_leftLim s) hev
      rwa [hleft] at hlim

/-- If a càdlàg path attains or approaches from the left the maximum over `[0, 1]` at a time
`b < t`, then its shifted supremum over `[0, 1 - b]` is that maximum minus its value at `b`. -/
private lemma supOn_shift_eq_max_of_peak_lt {w : ℝ≥0 → ℝ} (hw : IsCadlag w) {b t : ℝ≥0}
    (hbt : b < t) (ht1 : t ≤ 1)
    (hpeak : max (w t) (Function.leftLim w t) = ⨆ u : Set.Iic (1 : ℝ≥0), w u) :
    supOn 0 (1 - b) (fun u ↦ w (b + u) - w b) =
      (⨆ u : Set.Iic (1 : ℝ≥0), w u) - w b := by
  have hbdd := bddAbove_image_Iic_one hw
  have hbsub := isCadlag_shift_sub hw b
  have hb_le_one : b ≤ 1 := hbt.le.trans ht1
  have hR_le : supOn 0 (1 - b) (fun u ↦ w (b + u) - w b) ≤
      (⨆ u : Set.Iic (1 : ℝ≥0), w u) - w b := by
    refine ciSup_le fun n ↦ ?_
    have hbu : b + (0 + min (1 - b) (TopologicalSpace.denseSeq ℝ≥0 n)) ∈ Set.Iic (1 : ℝ≥0) := by
      simp only [zero_add, Set.mem_Iic]
      calc b + min (1 - b) (TopologicalSpace.denseSeq ℝ≥0 n)
          ≤ b + (1 - b) := add_le_add_right (min_le_left _ _) b
        _ = 1 := add_tsub_cancel_of_le hb_le_one
    have hle : w (b + (0 + min (1 - b) (TopologicalSpace.denseSeq ℝ≥0 n))) ≤
        ⨆ u : Set.Iic (1 : ℝ≥0), w u := le_ciSup_set hbdd hbu
    linarith
  refine le_antisymm hR_le ?_
  have hwt_le : w t ≤ ⨆ u : Set.Iic (1 : ℝ≥0), w u := by
    rw [← hpeak]
    exact le_max_left _ _
  rcases eq_or_lt_of_le hwt_le with hwt | hwt_lt
  · have hmem : t - b ∈ Set.Icc (0 : ℝ≥0) (1 - b) := by
      refine ⟨zero_le, ?_⟩
      exact tsub_le_tsub_right ht1 b
    have hle := supOn_zero_le_of_mem_Icc hbsub (1 - b) hmem
    have hwbt : w (b + (t - b)) - w b = w t - w b := by
      rw [add_tsub_cancel_of_le hbt.le]
    rw [hwbt] at hle
    rw [← hwt]
    exact hle
  · have hleft : Function.leftLim w t = ⨆ u : Set.Iic (1 : ℝ≥0), w u := by
      rcases le_total (w t) (Function.leftLim w t) with h | h
      · have hmax_eq : max (w t) (Function.leftLim w t) = Function.leftLim w t :=
          max_eq_right h
        rw [hpeak] at hmax_eq
        exact hmax_eq.symm
      · have hmax_eq : max (w t) (Function.leftLim w t) = w t := max_eq_left h
        rw [hpeak] at hmax_eq
        linarith
    have htpos : 0 < t := lt_of_le_of_lt zero_le hbt
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_pos htpos
    have hlim_w : Tendsto w (𝓝[<] t) (𝓝 (Function.leftLim w t)) :=
      hw.tendsto_nhdsLT_leftLim t
    have hlim_sub : Tendsto (fun u ↦ w u - w b) (𝓝[<] t) (𝓝 (Function.leftLim w t - w b)) :=
      hlim_w.sub tendsto_const_nhds
    have hlim_shift : Tendsto (fun u ↦ w (b + (u - b)) - w b) (𝓝[<] t)
        (𝓝 (Function.leftLim w t - w b)) := by
      refine hlim_sub.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hbt)] with u hu
      have hbu : b + (u - b) = u := add_tsub_cancel_of_le hu.le
      rw [hbu]
    have hev : ∀ᶠ u in 𝓝[<] t, w (b + (u - b)) - w b ≤
        supOn 0 (1 - b) (fun v ↦ w (b + v) - w b) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hule : u ≤ (1 : ℝ≥0) := hu.le.trans ht1
      have humem : u - b ∈ Set.Icc (0 : ℝ≥0) (1 - b) :=
        ⟨zero_le, tsub_le_tsub_right (a := u) (b := 1) (c := b) hule⟩
      exact supOn_zero_le_of_mem_Icc hbsub (1 - b) humem
    have hfinal := le_of_tendsto hlim_shift hev
    rwa [hleft] at hfinal

/-- For fixed `0 ≤ a < b < 1`, the past supremum minus the value at `b` almost surely differs from
the future supremum of the shifted increments after `b`. -/
private theorem ae_ne_of_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable (Y t))
    (hYzero : ∀ᵐ ω ∂P, Y 0 ω = 0) (hYstat : HasStationaryIncrements Y P)
    (hFuture : HasIndepFutureIncrements Y (Filtration.induced Y hYm) P)
    (hDiff : ∀ t : ℝ≥0, 0 < t → NullSingletonClass (P.map (Y t)))
    {a b : ℝ≥0} (hab : a < b) :
    ∀ᵐ ω ∂P,
      supOn 0 a (fun t ↦ Y t ω) - Y b ω ≠
        supOn 0 (1 - b) (fun u ↦ Y (b + u) ω - Y b ω) := by
  let 𝓕 := Filtration.induced Y hYm
  have hAdapt : Adapted 𝓕 Y := hFuture.adapted
  have hInc := (hasIndepFutureIncrements_iff_forall_le (X := Y) (𝓕 := 𝓕) (P := P)).1 hFuture
  have hinc_diff : NullSingletonClass (P.map fun ω ↦ Y b ω - Y a ω) := by
    have hstat := hYstat a 0 (b - a)
    have hba : a + (b - a) = b := add_tsub_cancel_of_le hab.le
    have hsub : (fun ω ↦ Y (a + (b - a)) ω - Y a ω) =ᵐ[P] (fun ω ↦ Y b ω - Y a ω) := by
      filter_upwards with ω
      rw [hba]
    have h0 : (fun ω ↦ Y (0 + (b - a)) ω - Y 0 ω) =ᵐ[P] Y (b - a) := by
      filter_upwards [hYzero] with ω hω0
      simp [hω0]
    have hmap : P.map (fun ω ↦ Y b ω - Y a ω) = P.map (Y (b - a)) := by
      rw [Measure.map_congr hsub.symm, hstat.map_eq, Measure.map_congr h0]
    rw [hmap]
    exact hDiff (b - a) (tsub_pos_of_lt hab)
  let H : Ω → ℝ := fun ω ↦ supOn 0 a (fun t ↦ Y t ω)
  have hHmeas : Measurable[𝓕 a] H := by
    have hEq : H = fun ω ↦ ⨆ n : ℕ, Y (0 + min a (TopologicalSpace.denseSeq ℝ≥0 n)) ω := by
      funext ω
      rfl
    rw [hEq]
    refine Measurable.iSup fun n ↦ ?_
    have htn : 0 + min a (TopologicalSpace.denseSeq ℝ≥0 n) ≤ a := by
      simp
    exact (hAdapt _).mono (𝓕.mono htn) le_rfl
  have hHsub_meas : Measurable[𝓕 a] (fun ω ↦ H ω - Y a ω) :=
    hHmeas.sub (hAdapt a)
  have hD_meas_b : Measurable[𝓕 b] (fun ω ↦ H ω - Y b ω) :=
    (hHmeas.mono (𝓕.mono hab.le) le_rfl).sub (hAdapt b)
  have hD_meas : Measurable (fun ω ↦ H ω - Y b ω) :=
    hD_meas_b.mono (𝓕.le b) le_rfl
  have hD_diff : NullSingletonClass (P.map (fun ω ↦ H ω - Y b ω)) := by
    refine ⟨fun v ↦ ?_⟩
    have hindep_v : ∀ᵐ ω ∂P, H ω - Y b ω ≠ v := by
      have hY_meas_a : Measurable[𝓕 a] (fun ω ↦ (H ω - Y a ω) - v) :=
        hHsub_meas.sub measurable_const
      have hIndepFun : IndepFun (fun ω ↦ Y b ω - Y a ω) (fun ω ↦ (H ω - Y a ω) - v) P :=
        (IndepFun_iff_Indep _ _ _).2
          (indep_of_indep_of_le_right (hInc.2 a b hab.le) (Measurable.comap_le hY_meas_a))
      have hne := ae_ne_of_indepFun_of_noAtoms
        (((hYm b).sub (hYm a)).aemeasurable)
        ((hY_meas_a.mono (𝓕.le a) le_rfl).aemeasurable) hIndepFun hinc_diff
      filter_upwards [hne] with ω hω hEq
      apply hω
      show Y b ω - Y a ω = H ω - Y a ω - v
      linarith
    rw [Measure.map_apply_of_aemeasurable hD_meas.aemeasurable (measurableSet_singleton v)]
    have hset : (fun ω ↦ H ω - Y b ω) ⁻¹' {v} = {ω | H ω - Y b ω = v} := by
      ext ω
      simp
    rw [hset]
    simpa only [not_ne_iff] using ae_iff.1 hindep_v
  let R : Ω → ℝ := fun ω ↦ supOn 0 (1 - b) (fun u ↦ Y (b + u) ω - Y b ω)
  have hFutMeas : Measurable (fun ω ↦ fun t : ℝ≥0 ↦ Y (b + t) ω - Y b ω) :=
    measurable_pi_iff.2 fun t ↦ (hYm (b + t)).sub (hYm b)
  have hRmeas : Measurable R :=
    (measurable_supOn 0 (1 - b)).comp hFutMeas
  have hIndepR_D : Indep (MeasurableSpace.comap R inferInstance)
      (MeasurableSpace.comap (fun ω ↦ H ω - Y b ω) inferInstance) P := by
    have h1 : Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ Y (b + t) ω - Y b ω) inferInstance)
        (MeasurableSpace.comap (fun ω ↦ H ω - Y b ω) inferInstance) P :=
      indep_of_indep_of_le_right (hFuture.indep b) (Measurable.comap_le hD_meas_b)
    have hcomp : Measurable[MeasurableSpace.comap
        (fun ω (t : ℝ≥0) ↦ Y (b + t) ω - Y b ω) inferInstance] R :=
      (measurable_supOn 0 (1 - b)).comp (comap_measurable (fun ω (t : ℝ≥0) ↦ Y (b + t) ω - Y b ω))
    exact indep_of_indep_of_le_left h1 hcomp.comap_le
  have hne := ae_ne_of_indepFun_of_noAtoms hD_meas.aemeasurable hRmeas.aemeasurable
    ((IndepFun_iff_Indep _ _ _).2 hIndepR_D.symm) hD_diff
  simpa only [H, R] using hne

/-- For a real Lévy process with càdlàg paths, symmetric at time `1`, and not hitting `0` at time
`1`, the set of times at which the running maximum over `[0, 1]` is attained, or approached from the
left, is almost surely a subsingleton. -/
theorem unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (h : IsLevyProcess X P) (c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (s : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) (z : ∀ᵐ ω ∂P, X 1 ω ≠ 0) :
    ∀ᵐ ω ∂P, Set.Subsingleton {t : ℝ≥0 | t ≤ 1 ∧
      max (X t ω) (Function.leftLim (fun u ↦ X u ω) t) = maxProcess X 1 ω} := by
  obtain ⟨hprob, hmeas⟩ := Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable h
  let uniquePeakProbability : IsProbabilityMeasure P := hprob
  obtain ⟨Y, hYm, hYcad_all, hYX_ae⟩ :=
    exists_measurable_eq_of_aemeasurable_isCadlag hmeas c
  have hXY_ae : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := hYX_ae
  have hXY : IsVersion P X Y := fun t =>
    hYX_ae.mono fun ω hω => (hω t).symm
  have hYlevy : IsLevyProcess Y P := isLevyProcess_of_isVersion h hXY
  have hXYmap (t : ℝ≥0) : P.map (X t) = P.map (Y t) :=
    Measure.map_congr (hYX_ae.mono fun ω hω => (hω t).symm)
  have hYdiff : ∀ t : ℝ≥0, 0 < t → NullSingletonClass (P.map (Y t)) := by
    intro t ht
    rw [← hXYmap t]
    exact (Kallenberg.Internal.LevyProcesses.DiffuseTimes.symm_and_nullSingleton h c s z t ht).2
  have hFuture : HasIndepFutureIncrements Y (Filtration.induced Y hYm) P :=
    hasIndepFutureIncrements_induced_of_hasIndepIncrements hYm hYlevy.zero hYlevy.hasIndepIncrements
  have hgap : ∀ᵐ ω ∂P, ∀ p : ℚ≥0 × ℚ≥0,
      (p.1 : ℝ≥0) < (p.2 : ℝ≥0) → (p.2 : ℝ≥0) < 1 →
        supOn 0 (p.1 : ℝ≥0) (fun t ↦ Y t ω) - Y (p.2 : ℝ≥0) ω ≠
          supOn 0 (1 - (p.2 : ℝ≥0)) (fun u ↦ Y ((p.2 : ℝ≥0) + u) ω - Y (p.2 : ℝ≥0) ω) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : (p.1 : ℝ≥0) < (p.2 : ℝ≥0) ∧ (p.2 : ℝ≥0) < 1
    · filter_upwards [ae_ne_of_gap hYm hYlevy.zero hYlevy.hasStationaryIncrements hFuture hYdiff hp.1]
        with ω hω _ _
      exact hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hp
  have hYunique : ∀ᵐ ω ∂P, Set.Subsingleton {t : ℝ≥0 | t ≤ 1 ∧
      max (Y t ω) (Function.leftLim (fun u ↦ Y u ω) t) = maxProcess Y 1 ω} := by
    filter_upwards [hgap] with ω hωgap
    have hno_two : ∀ ⦃u v : ℝ≥0⦄, u < v →
        u ∈ {t : ℝ≥0 | t ≤ 1 ∧
          max (Y t ω) (Function.leftLim (fun u ↦ Y u ω) t) = maxProcess Y 1 ω} →
        v ∈ {t : ℝ≥0 | t ≤ 1 ∧
          max (Y t ω) (Function.leftLim (fun u ↦ Y u ω) t) = maxProcess Y 1 ω} →
        False := by
      intro u v huv hu hv
      obtain ⟨a, hua, hav⟩ := exists_nnrat_btwn huv
      obtain ⟨b, hab, hbv⟩ := exists_nnrat_btwn hav
      have hcad : IsCadlag (fun t ↦ Y t ω) := hYcad_all ω
      have hH : supOn 0 (a : ℝ≥0) (fun t ↦ Y t ω) = maxProcess Y 1 ω :=
        supOn_eq_max_of_peak_lt hcad hua (hav.le.trans hv.1) hu.2
      have hR : supOn 0 (1 - (b : ℝ≥0)) (fun t ↦ Y ((b : ℝ≥0) + t) ω - Y (b : ℝ≥0) ω) =
          maxProcess Y 1 ω - Y (b : ℝ≥0) ω :=
        supOn_shift_eq_max_of_peak_lt hcad hbv hv.1 hv.2
      exact hωgap (a, b) hab (hbv.trans_le hv.1) (by rw [hH, hR])
    intro u hu v hv
    rcases lt_trichotomy u v with huv | huv | huv
    · exact (hno_two huv hu hv).elim
    · exact huv
    · exact (hno_two huv hv hu).elim
  filter_upwards [hYunique, hXY_ae] with ω hYu hYX
  have hset : {t : ℝ≥0 | t ≤ 1 ∧
        max (Y t ω) (Function.leftLim (fun u ↦ Y u ω) t) = maxProcess Y 1 ω} =
      {t : ℝ≥0 | t ≤ 1 ∧
        max (X t ω) (Function.leftLim (fun u ↦ X u ω) t) = maxProcess X 1 ω} := by
    have hmax : maxProcess Y 1 ω = maxProcess X 1 ω := by
      simp only [maxProcess, hYX]
    ext t
    simp [hmax, hYX]
  rw [← hset]
  exact hYu

end Kallenberg.Internal.LevyProcesses.UniquePeak
