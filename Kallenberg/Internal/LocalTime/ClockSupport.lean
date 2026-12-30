/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.MarkMeasure
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.LocalTime.InitialIntervalDichotomy
public import Kallenberg.Internal.BrownianCalculus.TerminalCompensator
public import Kallenberg.PointProcesses.PoissonIntegralChecks
import all Kallenberg.Internal.LocalTime.GapPaths
import all Kallenberg.Internal.LocalTime.InitialIntervalDichotomy

/-! # Auxiliary results: Strict levels, occupation and count bounds

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-- A continuous nondecreasing clock supported on the closure of the visit times is flat on every
open gap of those visit times. -/
theorem ClockSupport.flat_of_mem_gap {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S}
    {l : ℝ≥0 → ℝ} (hlmono : Monotone l) (hlcont : Continuous l)
    (hsupport : (pathMeasure l).support = closure (x.timesAt a)) {s r : ℝ≥0}
    (_hs : s ∈ gapStarts (x.timesAt a)) (hsr : s < r)
    (hr : (r : ℝ≥0∞) < gapEnd (x.timesAt a) s) : l r = l s := by
  have hsub : Set.Ioc s r ⊆ ((pathMeasure l).support)ᶜ := by
    intro q hq
    rw [hsupport, Set.mem_compl_iff]
    intro hqcl
    have hqgap : (q : ℝ≥0∞) < gapEnd (x.timesAt a) s :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hq.2) hr
    exact (not_lt_of_ge (gapEnd_le_of_mem_closure hq.1 hqcl)) hqgap
  have hnull : pathMeasure l (Set.Ioc s r) = 0 :=
    measure_mono_null hsub Measure.measure_compl_support
  rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc hlmono hlcont.isRightContinuous] at hnull
  have hle : l r - l s ≤ 0 := by simpa only [ENNReal.ofReal_eq_zero] using hnull
  exact le_antisymm (sub_nonpos.mp hle) (hlmono hsr.le)

/-- The levels of a continuous nondecreasing clock at distinct gap starts are strictly increasing
when its support is the closure of the visit times. -/
theorem ClockSupport.strictMonoOn_gapStarts {S : Type*} [TopologicalSpace S] {a : S}
    {x : CadlagPath S} {l : ℝ≥0 → ℝ} (hlmono : Monotone l) (hlcont : Continuous l)
    (hsupport : (pathMeasure l).support = closure (x.timesAt a)) :
    StrictMonoOn l (gapStarts (x.timesAt a)) := by
  intro s hs r hr hsr
  have hle : l s ≤ l r := hlmono hsr.le
  by_contra hnot
  have heq : l s = l r := le_antisymm hle (not_lt.mp hnot)
  obtain ⟨v, hsv, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs.2
  obtain ⟨q, hsq, hq⟩ := exists_between (show s < min r v from lt_min hsr (ENNReal.coe_lt_coe.mp hsv))
  have hqgap : (q : ℝ≥0∞) < gapEnd (x.timesAt a) s :=
    lt_trans (ENNReal.coe_lt_coe.mpr (hq.trans_le (min_le_right _ _))) hv
  obtain ⟨u, hru, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr.2
  have hflat_s : l q = l s := ClockSupport.flat_of_mem_gap hlmono hlcont hsupport hs hsq hqgap
  have hflat_r : l u = l r := ClockSupport.flat_of_mem_gap hlmono hlcont hsupport hr
    (ENNReal.coe_lt_coe.mp hru) hu
  have hqu : q < u := (hq.trans_le (min_le_left _ _)).trans (ENNReal.coe_lt_coe.mp hru)
  have hnull : pathMeasure l (Set.Ioc q u) = 0 := by
    rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc hlmono hlcont.isRightContinuous,
      hflat_s, hflat_r, heq, sub_self, ENNReal.ofReal_zero]
  have hsub : Set.Ioo q u ⊆ Set.Ioc q u := fun z hz ↦ ⟨hz.1, hz.2.le⟩
  have hnull' : pathMeasure l (Set.Ioo q u) = 0 := measure_mono_null hsub hnull
  have hrsupport : r ∈ (pathMeasure l).support := by rw [hsupport]; exact hr.1
  have hpos := (Measure.mem_support_iff_forall r).mp hrsupport (Set.Ioo q u)
    (isOpen_Ioo.mem_nhds ⟨hq.trans_le (min_le_left _ _), ENNReal.coe_lt_coe.mp hru⟩)
  rw [hnull'] at hpos
  exact (lt_irrefl 0) hpos

/-- A continuous nondecreasing clock starting at zero, whose support is the closure of the visit
times of a path initially at the visited state, is strictly positive at every positive time. -/
theorem ClockSupport.pos_of_pos {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S}
    {l : ℝ≥0 → ℝ} (hl0 : l 0 = 0) (hlmono : Monotone l) (hlcont : Continuous l)
    (hsupport : (pathMeasure l).support = closure (x.timesAt a)) (hx0 : x.1 0 = a)
    {t : ℝ≥0} (ht : 0 < t) : 0 < l t := by
  have hnonneg : ∀ r, 0 ≤ l r := fun r ↦ by simpa [hl0] using hlmono (bot_le : 0 ≤ r)
  have hzero_support : 0 ∈ (pathMeasure l).support := by
    rw [hsupport]
    exact subset_closure hx0
  by_contra hnot
  have hlt0 : l t = 0 := le_antisymm (le_of_not_gt hnot) (hnonneg t)
  have hIoc : pathMeasure l (Set.Ioc 0 t) = 0 := by
    rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc hlmono hlcont.isRightContinuous,
      hlt0, hl0, sub_zero, ENNReal.ofReal_zero]
  have hsub : Set.Iio t ⊆ ({0} : Set ℝ≥0) ∪ Set.Ioc 0 t := by
    intro r hr
    by_cases hr0 : r = 0
    · exact Set.mem_union_left _ hr0
    · exact Set.mem_union_right _ ⟨pos_iff_ne_zero.mpr hr0, hr.le⟩
  have hnull : pathMeasure l (Set.Iio t) = 0 := by
    apply le_antisymm _ bot_le
    calc
      pathMeasure l (Set.Iio t) ≤ pathMeasure l (({0} : Set ℝ≥0) ∪ Set.Ioc 0 t) :=
        measure_mono hsub
      _ ≤ pathMeasure l ({0} : Set ℝ≥0) + pathMeasure l (Set.Ioc 0 t) := measure_union_le _ _
      _ = 0 := by rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_singleton_zero hlmono, hIoc, add_zero]
  have hpos := (Measure.mem_support_iff_forall 0).mp hzero_support (Set.Iio t)
    (isOpen_Iio.mem_nhds ht)
  rw [hnull] at hpos
  exact (lt_irrefl 0) hpos

/-- Zero cannot be the left end of a gap for a clock that is positive at every positive time. -/
theorem ClockSupport.not_mem_gapStarts_zero {S : Type*} [TopologicalSpace S] {a : S}
    {x : CadlagPath S} {l : ℝ≥0 → ℝ} (hl0 : l 0 = 0) (hlmono : Monotone l) (hlcont : Continuous l)
    (hsupport : (pathMeasure l).support = closure (x.timesAt a)) (hx0 : x.1 0 = a) :
    0 ∉ gapStarts (x.timesAt a) := by
  intro hs
  obtain ⟨r, h0r, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs.2
  have hflat := ClockSupport.flat_of_mem_gap hlmono hlcont hsupport hs (ENNReal.coe_pos.mp h0r) hr
  have hpos := ClockSupport.pos_of_pos hl0 hlmono hlcont hsupport hx0 (ENNReal.coe_pos.mp h0r)
  rw [hflat, hl0] at hpos
  exact (lt_irrefl 0) hpos

/-- If a measure agrees with the excursion point measure on the closed level restriction, the
completed excursion count at `t` bounds the masses of the strict and closed rectangles at level
`(l t).toNNReal`, for every mark set, measurable or not. -/
theorem ClockSupport.count_bounds {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSingletonClass (CadlagPath S)] {a : S} {x : CadlagPath S} {l : ℝ≥0 → ℝ}
    {μ : Measure (ℝ≥0 × CadlagPath S)} (hl0 : l 0 = 0) (hlmono : Monotone l)
    (hlcont : Continuous l) (hsupport : (pathMeasure l).support = closure (x.timesAt a))
    (hrestrict : μ.restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r)} ×ˢ Set.univ) =
      x.excursionPointMeasure a l) (t : ℝ≥0) (A : Set (CadlagPath S)) :
    μ (Set.Iio (l t).toNNReal ×ˢ A) ≤ (x.excursionCount a t A : ℝ≥0∞) ∧
      (x.excursionCount a t A : ℝ≥0∞) ≤ μ (Set.Iic (l t).toNNReal ×ˢ A) := by
  let y : ℝ≥0 := (l t).toNNReal
  let R : Set (ℝ≥0 × CadlagPath S) :=
    {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r)} ×ˢ Set.univ
  have hltnonneg : 0 ≤ l t := by simpa [hl0] using hlmono (bot_le : 0 ≤ t)
  have hyterm : (y : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r) := by
    calc
      (y : ℝ≥0∞) = ENNReal.ofReal (y : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ = ENNReal.ofReal (l t) := by rw [Real.coe_toNNReal _ hltnonneg]
      _ ≤ ⨆ r, ENNReal.ofReal (l r) := le_iSup (fun r ↦ ENNReal.ofReal (l r)) t
  have hRmeas : MeasurableSet R :=
    (measurableSet_le measurable_coe_nnreal_ennreal measurable_const).prod MeasurableSet.univ
  have hμeq (B : Set ℝ≥0) (hB : B ⊆ Set.Iic y) :
      μ (B ×ˢ A) = x.excursionPointMeasure a l (B ×ˢ A) := by
    have hBR : B ×ˢ A ⊆ R := by
      intro z hz
      exact ⟨le_trans (ENNReal.coe_le_coe.mpr (hB hz.1)) hyterm, Set.mem_univ _⟩
    calc
      μ (B ×ˢ A) = (μ.restrict R) (B ×ˢ A) := by
        rw [Measure.restrict_apply' hRmeas, Set.inter_eq_self_of_subset_left hBR]
      _ = x.excursionPointMeasure a l (B ×ˢ A) :=
        congrArg (fun ρ : Measure (ℝ≥0 × CadlagPath S) ↦ ρ (B ×ˢ A)) hrestrict
  let low : Set ℝ≥0 := {s ∈ gapStarts (x.timesAt a) |
    (l s).toNNReal ∈ Set.Iio y ∧ x.excursionFrom a s ∈ A}
  let completed : Set ℝ≥0 := {s ∈ gapStarts (x.timesAt a) |
    gapEnd (x.timesAt a) s ≤ t ∧ x.excursionFrom a s ∈ A}
  let high : Set ℝ≥0 := {s ∈ gapStarts (x.timesAt a) |
    (l s).toNNReal ∈ Set.Iic y ∧ x.excursionFrom a s ∈ A}
  have hlow : low ⊆ completed := by
    intro s hs
    refine ⟨hs.1, ?_, hs.2.2⟩
    have hst : s < t := by
      by_contra hnot
      have hts : t ≤ s := le_of_not_gt hnot
      exact (not_lt_of_ge (Real.toNNReal_le_toNNReal (hlmono hts))) hs.2.1
    by_contra hnot
    have htgap : (t : ℝ≥0∞) < gapEnd (x.timesAt a) s := lt_of_not_ge hnot
    have heq := ClockSupport.flat_of_mem_gap hlmono hlcont hsupport hs.1 hst htgap
    have hne : (l s).toNNReal ≠ y := ne_of_lt hs.2.1
    exact hne (congrArg Real.toNNReal heq).symm
  have hhigh : completed ⊆ high := by
    intro s hs
    have hst : s < t := ENNReal.coe_lt_coe.mp (lt_of_lt_of_le hs.1.2 hs.2.1)
    exact ⟨hs.1, Real.toNNReal_le_toNNReal (hlmono hst.le), hs.2.2⟩
  have hlowmass : μ (Set.Iio y ×ˢ A) = (low.encard : ℝ≥0∞) := by
    rw [hμeq (Set.Iio y) (Set.Iio_subset_Iic_self),
      MarkMeasure.excursionPointMeasure_apply]
  have hhighmass : μ (Set.Iic y ×ˢ A) = (high.encard : ℝ≥0∞) := by
    rw [hμeq (Set.Iic y) (fun _ hz ↦ hz), MarkMeasure.excursionPointMeasure_apply]
  constructor
  · change μ (Set.Iio y ×ˢ A) ≤ (completed.encard : ℝ≥0∞)
    rw [hlowmass]
    exact ENat.toENNReal_mono (Set.encard_mono hlow)
  · change (completed.encard : ℝ≥0∞) ≤ μ (Set.Iic y ×ˢ A)
    rw [hhighmass]
    exact ENat.toENNReal_mono (Set.encard_mono hhigh)

private lemma exists_early_finite_gapStarts_of_finite_rectangle {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [MeasurableSingletonClass (CadlagPath S)] {a : S} {x : CadlagPath S}
    {l : ℝ≥0 → ℝ} {μ : Measure (ℝ≥0 × CadlagPath S)} (hl0 : l 0 = 0)
    (hlmono : Monotone l) (hlcont : Continuous l)
    (hrestrict : μ.restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r)} ×ˢ Set.univ) =
      x.excursionPointMeasure a l)
    (hfin : μ (Set.Iic 1 ×ˢ Set.univ) < ∞) :
    ∃ T : ℝ≥0, 0 < T ∧ {s ∈ gapStarts (x.timesAt a) | s < T}.Finite := by
  let R : Set (ℝ≥0 × CadlagPath S) :=
    {s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (l r)} ×ˢ Set.univ
  let G : Set ℝ≥0 := {s ∈ gapStarts (x.timesAt a) |
    (l s).toNNReal ∈ Set.Iic 1 ∧ x.excursionFrom a s ∈ Set.univ}
  have hμrestrict := congrArg (fun ρ : Measure (ℝ≥0 × CadlagPath S) ↦
    ρ (Set.Iic (1 : ℝ≥0) ×ˢ Set.univ)) hrestrict
  have hexfin : x.excursionPointMeasure a l (Set.Iic 1 ×ˢ Set.univ) < ∞ := by
    rw [← hμrestrict]
    exact (Measure.restrict_le_self _).trans_lt hfin
  have hmarkeq : x.excursionPointMeasure a l (Set.Iic 1 ×ˢ Set.univ) =
      ((G.encard : ℕ∞) : ℝ≥0∞) := by
    simpa only [G] using
      (MarkMeasure.excursionPointMeasure_apply a x l (Set.Iic 1) Set.univ)
  have hcardtop : ((G.encard : ℕ∞) : ℝ≥0∞) ≠ ∞ := by
    rw [← hmarkeq]
    exact hexfin.ne
  have hGtop : (G.encard : ℕ∞) ≠ ⊤ := by
    intro htop
    apply hcardtop
    simp only [htop, ENat.toENNReal_top]
  have hGfin : G.Finite := Set.encard_ne_top_iff.mp hGtop
  have hev : Set.Iio (1 : ℝ) ∈ 𝓝 (l 0) := Iio_mem_nhds (by simp [hl0])
  have hpre : l ⁻¹' Set.Iio 1 ∈ 𝓝 0 := hlcont.continuousAt hev
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let T : ℝ≥0 := Real.toNNReal (δ / 2)
  have hTpos : 0 < T := Real.toNNReal_pos.mpr (half_pos hδpos)
  have hTmem : T ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg T)]
    rw [Real.coe_toNNReal _ (half_pos hδpos).le]
    exact half_lt_self hδpos
  have hTlt : l T < 1 := hball hTmem
  refine ⟨T, hTpos, hGfin.subset ?_⟩
  intro s hs
  have hls : l s ≤ 1 := (hlmono hs.2.le).trans hTlt.le
  exact ⟨hs.1, by simpa using Real.toNNReal_le_toNNReal hls, Set.mem_univ _⟩

private lemma exists_initial_interval_of_finite_gapStarts {S : Type*} [TopologicalSpace S]
    [T1Space S] {a : S} {x : CadlagPath S} {T : ℝ≥0} (hT : 0 < T) (hx0 : x.1 0 = a)
    (hfin : {s ∈ gapStarts (x.timesAt a) | s < T}.Finite)
    (hzero : 0 ∉ gapStarts (x.timesAt a)) :
    ∃ ε : ℝ≥0, 0 < ε ∧ Set.Ico 0 ε ⊆ x.timesAt a := by
  let F : Set ℝ≥0 := {s ∈ gapStarts (x.timesAt a) | s < T}
  have h0cl : 0 ∈ closure (x.timesAt a) := subset_closure hx0
  obtain ⟨ε, hεpos, hno⟩ : ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ s < ε, s ∉ gapStarts (x.timesAt a) := by
    by_cases hne : F.Nonempty
    · obtain ⟨m, hm, hmin⟩ := Set.exists_min_image F id hfin hne
      refine ⟨m, ?_, ?_⟩
      · exact pos_iff_ne_zero.mpr fun hm0 ↦ hzero (hm0 ▸ hm.1)
      · intro s hs hgs
        have hsF : s ∈ F := ⟨hgs, hs.trans hm.2⟩
        exact (not_lt_of_ge (hmin s hsF)) hs
    · refine ⟨T, hT, ?_⟩
      intro s hs hgs
      exact hne ⟨s, hgs, hs⟩
  have hdecomp := (compl_closure_eq_iUnion_gaps (C := x.timesAt a) h0cl).1
  have hcl : Set.Iio ε ⊆ closure (x.timesAt a) := by
    intro r hr
    by_contra hrcl
    have hrcomp : r ∈ (closure (x.timesAt a))ᶜ := hrcl
    rw [hdecomp] at hrcomp
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hrcomp
    obtain ⟨s, hs, hsr, _⟩ := hrcomp
    exact hno s (hsr.trans hr) hs
  have hint : Set.Iio ε ⊆ interior (closure (x.timesAt a)) :=
    interior_maximal hcl isOpen_Iio
  refine ⟨ε, hεpos, ?_⟩
  intro r hr
  exact interior_closure_subset_of_rightClosed (timesAt_rightClosed x a) (hint hr.2)

private lemma occupation_pos_of_finite_gapStarts {S : Type*} [TopologicalSpace S]
    [T1Space S] {a : S} {x : CadlagPath S} {T : ℝ≥0} (hT : 0 < T) (hx0 : x.1 0 = a)
    (hfin : {s ∈ gapStarts (x.timesAt a) | s < T}.Finite)
    (hzero : 0 ∉ gapStarts (x.timesAt a)) : 0 < lebesgueNNReal (x.timesAt a) := by
  obtain ⟨ε, hεpos, hsub⟩ := exists_initial_interval_of_finite_gapStarts hT hx0 hfin hzero
  calc
    0 < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hεpos
    _ = lebesgueNNReal (Set.Ico 0 ε) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
      simp
    _ ≤ lebesgueNNReal (x.timesAt a) := measure_mono hsub

/-- Check of `IsExcursionLocalTime`, for the constant `c`: it is `0` iff almost surely `X` spends no
time at `a`. If `ν` is finite, which is the case where `a` is absorbing or `X` stays at `a` for an
exponential time, then `c > 0`, so that `L` is a multiple of the time spent at `a`. -/
theorem excursionLocalTime_const_eq_zero_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {S : Type v} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
    (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}
    (hL : IsExcursionLocalTime 𝓕 P a X ν c L) :
    (c = 0 ↔ ∀ᵐ ω ∂P, lebesgueNNReal ((X ω).timesAt a) = 0) ∧ (IsFiniteMeasure ν → 0 < c) := by
  have hIff : c = 0 ↔ ∀ᵐ ω ∂P, lebesgueNNReal ((X ω).timesAt a) = 0 := by
    constructor
    · intro hc
      filter_upwards [hL.ae_lebesgueNNReal_eq] with ω hω
      have hunion : (X ω).timesAt a = ⋃ n : ℕ, (X ω).timesAt a ∩ Set.Iic (n : ℝ≥0) := by
        ext t
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · intro ht
          obtain ⟨n, hn⟩ := exists_nat_ge t
          exact ⟨n, ht, hn⟩
        · rintro ⟨n, ht, -⟩
          exact ht
      rw [hunion]
      apply measure_iUnion_null
      intro n
      rw [hω (n : ℝ≥0), hc]
      simp
    · intro hzero
      by_contra hc
      have hcpos : 0 < (c : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hc : 0 < c)
      have hfalse : ∀ᵐ ω ∂P, False := by
        filter_upwards [hzero, hL.ae_lebesgueNNReal_eq, hL.ae_zero, hL.ae_monotone,
          hL.ae_continuous, hL.ae_support_eq, h0] with ω hzeroω hocc hl0 hmono hcont hsupp hx0
        have hnull : lebesgueNNReal ((X ω).timesAt a ∩ Set.Iic 1) = 0 :=
          measure_mono_null Set.inter_subset_left hzeroω
        have heq := hocc 1
        rw [hnull] at heq
        have hprod : (c : ℝ) * L 1 ω ≤ 0 := ENNReal.ofReal_eq_zero.mp heq.symm
        have hclockpos : 0 < L 1 ω :=
          ClockSupport.pos_of_pos hl0 hmono hcont hsupp hx0 zero_lt_one
        exact (not_lt_of_ge hprod) (mul_pos hcpos hclockpos)
      exact hfalse.exists.elim fun _ h ↦ h
  refine ⟨hIff, ?_⟩
  intro hν
  let _ : IsFiniteMeasure ν := hν
  refine pos_iff_ne_zero.mpr ?_
  intro hc
  have hzero := hIff.mp hc
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
  let _ : SigmaFinite ν := hξ.sigmaFinite
  let _ : IsProbabilityMeasure P' :=
    Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  let B : Set (ℝ≥0 × CadlagPath S) := Set.Iic 1 ×ˢ Set.univ
  have hBmeas : MeasurableSet B := measurableSet_Iic.prod MeasurableSet.univ
  have hIntensity : (lebesgueNNReal.prod ν) B ≠ ∞ := by
    rw [Measure.prod_prod, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hLaw := hξ.isPoissonProcess.hasLaw_apply B hBmeas hIntensity
  have hfin_ae : ∀ᵐ ω ∂P', ξ ω B < ∞ := by
    refine (hLaw.ae_iff (p := fun z : ℝ≥0∞ ↦ z < ∞) (measurableSet_lt measurable_id measurable_const).mem).2 ?_
    rw [ae_map_iff measurable_from_nat.aemeasurable measurableSet_Iio]
    exact ae_of_all _ fun n ↦ ENNReal.natCast_lt_top n
  let _ : StandardBorelSpace (CadlagPath S) :=
    (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  have hfalse : ∀ᵐ ω ∂P', False := by
    filter_upwards [hfin_ae, hξ.ae_restrict_eq,
      hξ.measurePreserving.quasiMeasurePreserving.ae h0,
      hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_zero,
      hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_monotone,
      hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_continuous,
      hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_support_eq,
      hξ.measurePreserving.quasiMeasurePreserving.ae hzero]
      with ω hfin hrestrict hx0 hl0 hmono hcont hsupp hzeroω
    have hrestrict' : (ξ ω).restrict
        ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ ⨆ r, ENNReal.ofReal (L r (π ω))} ×ˢ Set.univ) =
        (X (π ω)).excursionPointMeasure a fun t ↦ L t (π ω) := by
      simpa only [terminalValue] using hrestrict
    obtain ⟨T, hT, hF⟩ := exists_early_finite_gapStarts_of_finite_rectangle
      hl0 hmono hcont hrestrict' hfin
    have hgap0 : 0 ∉ gapStarts ((X (π ω)).timesAt a) :=
      ClockSupport.not_mem_gapStarts_zero hl0 hmono hcont hsupp hx0
    have hpos : 0 < lebesgueNNReal ((X (π ω)).timesAt a) :=
      occupation_pos_of_finite_gapStarts hT hx0 hF hgap0
    exact (ne_of_gt hpos) hzeroω
  exact hfalse.exists.elim fun _ h ↦ h

end Kallenberg.Internal.LocalTime
