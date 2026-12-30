/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LocalTime.TanakaTransform
public import Kallenberg.Internal.LocalTime.BrownianSupport
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.LocalTime.PotentialRevuzDuality
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.BrownianCalculus.TerminalCompensator
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
import all Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
public import Kallenberg.Internal.PointProcesses.ExpNeg

/-! # Auxiliary results: Strict upper-height tail

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.UnitExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### The set of paths exceeding a positive height -/

/-- The set of paths that reach a level strictly above `h`. -/
private def heightSet (h : ℝ≥0) : Set (CadlagPath ℝ) := {u | ∃ t : ℝ≥0, (h : ℝ) < u.1 t}

/-- The set of paths reaching a level strictly above `h` is measurable, since a right-continuous
path reaches it at a rational time. -/
private lemma measurableSet_heightSet (h : ℝ≥0) : MeasurableSet (heightSet h) := by
  classical
  have heval : ∀ q : ℚ≥0, Measurable fun u : CadlagPath ℝ ↦ u.1 (q : ℝ≥0) := fun q ↦
    (measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe
  have hset : heightSet h = ⋃ q : ℚ≥0, {u : CadlagPath ℝ | (h : ℝ) < u.1 (q : ℝ≥0)} := by
    ext u
    constructor
    · rintro ⟨t, ht⟩
      have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, (h : ℝ) < u.1 s :=
        (u.2.isRightContinuous t).eventually (isOpen_Ioi.mem_nhds ht)
      obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
      obtain ⟨q, htq, hqε⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε by linarith)
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := (NNReal.coe_nonneg t).trans htq.le
      let q' : ℚ≥0 := ⟨q, by exact_mod_cast hq0⟩
      refine Set.mem_iUnion.2 ⟨q', ?_⟩
      have hq'_ge : t < (q' : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe]
        exact htq
      have hq'_mem : (q' : ℝ≥0) ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_comm, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg]
        · change ((q' : ℚ) : ℝ) - (t : ℝ) < ε
          change (q : ℝ) - (t : ℝ) < ε
          linarith
        · change (0 : ℝ) ≤ ((q' : ℚ) : ℝ) - (t : ℝ)
          change (0 : ℝ) ≤ (q : ℝ) - (t : ℝ)
          linarith
      exact hUsub ⟨hq'_mem, hq'_ge⟩
    · intro hqu
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hqu
      rcases hqu with ⟨q, hq⟩
      exact ⟨(q : ℝ≥0), hq⟩
  rw [hset]
  exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const (heval q)

/-- Under an excursion law, the set of excursions is a full set. -/
private lemma measure_inter_excursionPaths {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν)
    (s : Set (CadlagPath ℝ)) : ν (excursionPaths 0 ∩ s) = ν s := by
  have hcompl : ν (excursionPaths 0)ᶜ = 0 := support_excursion hν
  have hdiff : ν (s \ excursionPaths 0) = 0 :=
    le_antisymm ((measure_mono fun _ hu ↦ hu.2).trans_eq hcompl) bot_le
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc ν s ≤ ν ((excursionPaths 0 ∩ s) ∪ (s \ excursionPaths 0)) := by
        refine measure_mono fun u hu ↦ ?_
        by_cases h : u ∈ excursionPaths 0
        · exact Or.inl ⟨h, hu⟩
        · exact Or.inr ⟨hu, h⟩
    _ ≤ ν (excursionPaths 0 ∩ s) + ν (s \ excursionPaths 0) := measure_union_le _ _
    _ = ν (excursionPaths 0 ∩ s) := by rw [hdiff, add_zero]

/-! ### Deterministic hitting and gap facts -/

/-- The first positive time at which the path `x` hits the level `y`, in `[0, ∞]`. -/
private noncomputable def posHit (x : ℝ≥0 → ℝ) (y : ℝ) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ x t = y})

/-- The hitting time of a continuous path is at most a positive hitting time. -/
private lemma posHit_le_of_eq {x : ℝ≥0 → ℝ} (hx0 : x 0 = 0) {y : ℝ} (hy : 0 < y) {t : ℝ≥0}
    (ht : x t = y) : posHit x y ≤ (t : WithTop ℝ≥0) := by
  have htpos : 0 < t := by
    refine pos_iff_ne_zero.2 fun ht0 ↦ hy.ne' ?_
    rw [ht0, hx0] at ht
    exact ht.symm
  exact sInf_le ⟨t, ⟨htpos, ht⟩, rfl⟩

/-- A continuous path starting at `0` that exceeds a positive level hits it in finite time. -/
private lemma posHit_ne_top_of_exists_gt {x : ℝ≥0 → ℝ} (hx : Continuous x) (hx0 : x 0 = 0)
    {y : ℝ} (hy : 0 < y) (hex : ∃ t : ℝ≥0, y < x t) : posHit x y ≠ ⊤ := by
  obtain ⟨t, ht⟩ := hex
  have hmem : y ∈ Set.Icc (x 0) (x t) := ⟨by rw [hx0]; exact hy.le, ht.le⟩
  obtain ⟨u, -, hxu⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ t) hx.continuousOn hmem
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (posHit_le_of_eq hx0 hy hxu)

/-- A continuous path starting at `0` is at a positive level `y` at its hitting time of `y`, if
this time is finite. -/
private lemma posHit_value {x : ℝ≥0 → ℝ} (hx : Continuous x) (hx0 : x 0 = 0) {y : ℝ}
    (hy : 0 < y) (hfin : posHit x y ≠ ⊤) : x ((posHit x y).untopD 0) = y := by
  let S : Set ℝ≥0 := {t | x t = y}
  have hSclosed : IsClosed S := isClosed_eq hx continuous_const
  have hne : S.Nonempty := by
    by_contra hne
    have hempty : {t : ℝ≥0 | 0 < t ∧ x t = y} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, ht⟩
      exact hne ⟨t, ht⟩
    have htop : posHit x y = ⊤ := by
      rw [posHit, hempty, Set.image_empty, WithTop.sInf_empty]
    exact hfin htop
  have hmem : sInf S ∈ S := hSclosed.csInf_mem hne (OrderBot.bddBelow S)
  have hpos : ∀ t ∈ S, 0 < t := by
    intro t ht
    refine pos_of_ne_zero fun h0 ↦ hy.ne' ?_
    rw [← ht, h0, hx0]
  have hposHit : posHit x y = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
    refine le_antisymm ?_ ?_
    · refine sInf_le ⟨sInf S, ⟨hpos _ hmem, hmem⟩, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      exact WithTop.coe_le_coe.2 (csInf_le (OrderBot.bddBelow S) ht)
  rw [hposHit, WithTop.untopD_coe]
  exact hmem

/-- A continuous path starting at `0` which is at a positive level `y` at some positive time hits
`y` at a finite time. -/
private lemma posHit_ne_top_of_eq {x : ℝ≥0 → ℝ} (hx0 : x 0 = 0) {y : ℝ} (hy : 0 < y) {t : ℝ≥0}
    (ht : x t = y) : posHit x y ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (posHit_le_of_eq hx0 hy ht)

/-- At a gap, the local time is constant on the open interval from its left end to its right end. -/
private lemma eq_on_gap {x : CadlagPath ℝ} {ℓ : ℝ≥0 → ℝ} (hmono : Monotone ℓ) (hcont : Continuous ℓ)
    (hsupp : (pathMeasure ℓ).support = closure (x.timesAt 0)) {s u : ℝ≥0}
    (hsu : s < u) (hu : (u : ℝ≥0∞) < gapEnd (x.timesAt 0) s) :
    ℓ u = ℓ s := by
  have hcl0 : pathMeasure ℓ (closure (x.timesAt 0))ᶜ = 0 := by
    rw [← hsupp]
    exact Measure.measure_compl_support
  have hsub : Set.Ioc s u ⊆ (closure (x.timesAt 0))ᶜ := by
    intro r hr
    rw [Set.mem_compl_iff]
    intro hrcl
    have hrlt : (r : ℝ≥0∞) < gapEnd (x.timesAt 0) s :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hr.2) hu
    exact (not_lt_of_ge (gapEnd_le_of_mem_closure hr.1 hrcl)) hrlt
  have hIoc0 : pathMeasure ℓ (Set.Ioc s u) = 0 := measure_mono_null hsub hcl0
  rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_Ioc hmono hcont.isRightContinuous,
    ENNReal.ofReal_eq_zero] at hIoc0
  exact le_antisymm (by linarith) (hmono hsu.le)

/-- In the point measure of excursions, no point lies in a measurable set `B` if none of its atoms
does. -/
private lemma excursionPointMeasure_eq_zero_of_forall {x : CadlagPath ℝ} (ℓ : ℝ≥0 → ℝ)
    {B : Set (ℝ≥0 × CadlagPath ℝ)} (hB : MeasurableSet B)
    (h : ∀ s ∈ gapStarts (x.timesAt 0), ((ℓ s).toNNReal, x.excursionFrom 0 s) ∉ B) :
    x.excursionPointMeasure 0 ℓ B = 0 := by
  rw [CadlagPath.excursionPointMeasure, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero]
  intro s
  rw [Measure.dirac_apply' _ hB]
  simp [Set.indicator, h s.1 s.2]

/-- If the point measure of excursions gives measure zero to a measurable set `B`, none of its atoms
lies in `B`. -/
private lemma not_mem_of_excursionPointMeasure_eq_zero {x : CadlagPath ℝ} (ℓ : ℝ≥0 → ℝ)
    {B : Set (ℝ≥0 × CadlagPath ℝ)} (hB : MeasurableSet B)
    (hzero : x.excursionPointMeasure 0 ℓ B = 0) {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt 0)) :
    ((ℓ s).toNNReal, x.excursionFrom 0 s) ∉ B := by
  rw [CadlagPath.excursionPointMeasure, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero] at hzero
  have ht := hzero ⟨s, hs⟩
  rw [Measure.dirac_apply' _ hB] at ht
  by_contra hmem
  simp [Set.indicator, hmem] at ht

/-- A mark of excursion law belonging to the height set has label at least the local time at the
first hit of the height. -/
private lemma not_mem_heightSet_of_label_lt {x : CadlagPath ℝ} (hx : Continuous x.1)
    {ℓ : ℝ≥0 → ℝ} (hmono : Monotone ℓ) (hcont : Continuous ℓ)
    (hsupp : (pathMeasure ℓ).support = closure (x.timesAt 0)) {h : ℝ≥0} (hh : 0 < h)
    {r : ℝ≥0} {s : ℝ≥0} (hs : s ∈ gapStarts (x.timesAt 0)) (hlabel : (ℓ s).toNNReal < r)
    (hr : r ≤ (ℓ ((posHit (fun t ↦ x.1 t) (h : ℝ)).untopD 0)).toNNReal) :
    x.excursionFrom 0 s ∉ heightSet h := by
  intro hmem
  rcases hmem with ⟨t, ht⟩
  have hxclosed : IsClosed (x.timesAt 0) := isClosed_eq hx continuous_const
  have hs0 : x.1 s = 0 := by
    have hmemC : s ∈ x.timesAt 0 := by
      have hcl := hs.1
      rwa [hxclosed.closure_eq] at hcl
    exact hmemC
  obtain ⟨hYpath, hlen_eq⟩ := excursionFrom_mem_excursionPaths hs
  have hY0 : (x.excursionFrom 0 s).1 0 = 0 := by
    rw [excursionFrom_apply hs 0, add_zero]
    have hmin : min (s : ℝ≥0∞) (gapEnd (x.timesAt 0) s) = (s : ℝ≥0∞) :=
      min_eq_left (le_of_lt hs.2)
    rw [hmin, ENNReal.toNNReal_coe]
    exact hs0
  have htpos : 0 < t := by
    refine pos_iff_ne_zero.2 fun ht0 ↦ ?_
    rw [ht0, hY0] at ht
    have hh_real : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.le
    linarith
  have htlt : (t : ℝ≥0∞) < (x.excursionFrom 0 s).excursionLength 0 := by
    by_contra hnot
    have htail := hYpath.2 t (le_of_not_gt hnot)
    rw [htail] at ht
    have hh_real : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.le
    linarith
  have hY_apply : (x.excursionFrom 0 s).1 t = x.1 (s + t) := by
    rw [excursionFrom_apply hs t]
    have hst_lt : ((s + t : ℝ≥0) : ℝ≥0∞) < gapEnd (x.timesAt 0) s := by
      rw [ENNReal.coe_add, ← hlen_eq]
      exact ENNReal.add_lt_add_left (by simp) htlt
    rw [min_eq_left hst_lt.le, ENNReal.toNNReal_coe]
  have hxst : (h : ℝ) < x.1 (s + t) := by
    rw [← hY_apply]
    exact ht
  have hmem_h : (h : ℝ) ∈ Set.Icc (x.1 s) (x.1 (s + t)) := by
    refine ⟨by rw [hs0]; exact hh.le, hxst.le⟩
  obtain ⟨u, ⟨hsu_le, hust_le⟩, hxu⟩ :=
    intermediate_value_Icc (a := s) (b := s + t) (le_add_right le_rfl) hx.continuousOn hmem_h
  have hsu : s < u := by
    rcases eq_or_lt_of_le hsu_le with hsu_eq | hlt
    · rw [← hsu_eq, hs0] at hxu
      have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
      exact absurd hxu.symm hh_ne
    · exact hlt
  have hust : (u : ℝ≥0∞) < gapEnd (x.timesAt 0) s := by
    have hu_le : ((u : ℝ≥0) : ℝ≥0∞) ≤ ((s + t : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr hust_le
    have hst_lt : ((s + t : ℝ≥0) : ℝ≥0∞) < gapEnd (x.timesAt 0) s := by
      rw [ENNReal.coe_add, ← hlen_eq]
      exact ENNReal.add_lt_add_left (by simp) htlt
    exact hu_le.trans_lt hst_lt
  have hu_pos : 0 < u := lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ s) hsu
  have hτ_le : posHit (fun t ↦ x.1 t) (h : ℝ) ≤ (u : WithTop ℝ≥0) := by
    exact sInf_le ⟨u, ⟨hu_pos, hxu⟩, rfl⟩
  have hτ_ne_top : posHit (fun t ↦ x.1 t) (h : ℝ) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le
  have hτ_le_u : (posHit (fun t ↦ x.1 t) (h : ℝ)).untopD 0 ≤ u := by
    rw [WithTop.untopD_le_iff hτ_ne_top]
    exact hτ_le
  have hℓu_eq : ℓ u = ℓ s := eq_on_gap hmono hcont hsupp hsu hust
  have hZ_le : (ℓ ((posHit (fun t ↦ x.1 t) (h : ℝ)).untopD 0)).toNNReal ≤ (ℓ s).toNNReal := by
    rw [← hℓu_eq]
    exact Real.toNNReal_mono (hmono hτ_le_u)
  exact (not_lt_of_ge (hr.trans hZ_le)) hlabel

/-- If no excursion of the gap point measure exceeds height `h`, the local time at the first hit of
any higher level `k > h` is at least the label parameter `r`. -/
private lemma hitting_le_of_void {x : CadlagPath ℝ} (hx : Continuous x.1) (hx0 : x.1 0 = 0)
    {ℓ : ℝ≥0 → ℝ} (hmono : Monotone ℓ) (hcont : Continuous ℓ)
    (hsupp : (pathMeasure ℓ).support = closure (x.timesAt 0)) {h k : ℝ≥0} (hh : 0 < h) (hhk : h < k)
    {r : ℝ≥0}
    (hvoid : ∀ s ∈ gapStarts (x.timesAt 0),
      ¬ ((ℓ s).toNNReal < r ∧ x.excursionFrom 0 s ∈ heightSet h))
    (hfin : posHit (fun t ↦ x.1 t) (k : ℝ) ≠ ⊤) :
    r ≤ (ℓ ((posHit (fun t ↦ x.1 t) (k : ℝ)).untopD 0)).toNNReal := by
  by_contra hnot
  rw [not_le] at hnot
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hh.trans hhk
  have hx0' : x.1 0 = 0 := hx0
  let τu : ℝ≥0 := (posHit (fun t ↦ x.1 t) (k : ℝ)).untopD 0
  have hxk : x.1 τu = (k : ℝ) :=
    posHit_value hx hx0' hkpos hfin
  have hnot_le : (ℓ τu).toNNReal < r := by
    simpa [τu] using hnot
  have hxclosed : IsClosed (x.timesAt 0) := isClosed_eq hx continuous_const
  have hτu_notcl : τu ∉ closure (x.timesAt 0) := by
    rw [hxclosed.closure_eq]
    change x.1 τu ≠ 0
    rw [hxk]
    exact hkpos.ne' 
  have h0cl : (0 : ℝ≥0) ∈ closure (x.timesAt 0) := by
    apply subset_closure
    simp [CadlagPath.timesAt, hx0]
  have hcompl_union := (compl_closure_eq_iUnion_gaps h0cl).1
  have hmem : τu ∈ (closure (x.timesAt 0))ᶜ := hτu_notcl
  rw [hcompl_union] at hmem
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨s, hs, hsu, hugap⟩
  have hℓ_eq : (ℓ s).toNNReal = (ℓ τu).toNNReal := by
    rw [eq_on_gap hmono hcont hsupp hsu hugap]
  have hle : (ℓ s).toNNReal < r := by
    rw [hℓ_eq]
    exact hnot_le
  have hYmem : x.excursionFrom 0 s ∈ heightSet h := by
    refine ⟨τu - s, ?_⟩
    rw [excursionFrom_apply hs (τu - s)]
    have hsub_add : (s + (τu - s) : ℝ≥0) = τu := add_tsub_cancel_of_le hsu.le
    have hmin : min (((s + (τu - s) : ℝ≥0) : ℝ≥0∞)) (gapEnd (x.timesAt 0) s) = (τu : ℝ≥0∞) := by
      rw [hsub_add]
      exact min_eq_left hugap.le
    rw [hmin, ENNReal.toNNReal_coe, hxk]
    exact_mod_cast hhk
  exact hvoid s hs ⟨hle, hYmem⟩

/-! ### Measurability and integrals for the Laplace-functional argument -/

/-- For `z : ℝ≥0`, the ENNReal exponential `e^{-z}` is the real exponential. -/
private lemma expNegENN_coe (z : ℝ≥0) :
    Kallenberg.Internal.PointProcesses.expNegENN (z : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(z : ℝ))) := by
  rw [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg, ENNReal.expNeg_coe]

/-- The integral of `e^{-r}` over `(z, ∞)` in `ℝ≥0` is `e^{-z}`. -/
private lemma lintegral_expNeg_Ioi_lebesgueNNReal (z : ℝ≥0) :
    ∫⁻ r in Set.Ioi z, ENNReal.ofReal (Real.exp (-(r : ℝ))) ∂lebesgueNNReal =
      Kallenberg.Internal.PointProcesses.expNegENN (z : ℝ≥0∞) := by
  rw [← lintegral_indicator measurableSet_Ioi,
    Kallenberg.Internal.BrownianCalculus.lintegral_lebesgueNNReal_eq_setIntegral_toNNReal]
  have hfun : (fun x : ℝ ↦
        (Set.Ioi z).indicator (fun r : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(r : ℝ)))) x.toNNReal) =
      (Set.Ioi (z : ℝ)).indicator (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) := by
    funext x
    by_cases hx : (0 : ℝ) ≤ x
    · have hiff : x.toNNReal ∈ Set.Ioi z ↔ x ∈ Set.Ioi (z : ℝ) := by
        constructor
        · intro h
          have h' : (z : ℝ) < (x.toNNReal : ℝ) := NNReal.coe_lt_coe.mpr h
          rwa [Real.coe_toNNReal x hx] at h'
        · intro h
          have h' : (z : ℝ) < (x.toNNReal : ℝ) := by rwa [Real.coe_toNNReal x hx]
          exact NNReal.coe_lt_coe.mp h'
      by_cases h : x.toNNReal ∈ Set.Ioi z
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h), Real.coe_toNNReal x hx]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun hh ↦ h (hiff.mpr hh))]
    · have hxnot : x ∉ Set.Ioi (z : ℝ) := by
        intro h
        exact hx ((NNReal.coe_nonneg z).trans h.le)
      have hxnot' : x.toNNReal ∉ Set.Ioi z := by
        intro h
        have hzero : x.toNNReal = 0 := Real.toNNReal_of_nonpos (le_of_not_ge hx)
        rw [hzero] at h
        exact (not_lt_of_ge (NNReal.coe_nonneg z)) (NNReal.coe_lt_coe.mpr h)
      rw [Set.indicator_of_notMem hxnot', Set.indicator_of_notMem hxnot]
  rw [hfun, setLIntegral_indicator measurableSet_Ioi]
  have hinter : Set.Ioi (z : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Ioi (z : ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (NNReal.coe_nonneg z).trans h.le⟩⟩
  rw [hinter, ← ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Set.Ioi (z : ℝ))) (integrableOn_exp_neg_Ioi (z : ℝ))
    (Eventually.of_forall fun x ↦ (Real.exp_pos (-x)).le)]
  rw [integral_exp_neg_Ioi, expNegENN_coe]

/-- The integral of `e^{-r}` over `[0, z]` in `ℝ≥0` is `1 - e^{-z}`. -/
private lemma lintegral_expNeg_Iic (z : ℝ≥0) :
    ∫⁻ r in Set.Iic z, ENNReal.ofReal (Real.exp (-(r : ℝ))) ∂lebesgueNNReal =
      1 - Kallenberg.Internal.PointProcesses.expNegENN (z : ℝ≥0∞) := by
  have htail := lintegral_expNeg_Ioi_lebesgueNNReal z
  have htail_ne_top : ∫⁻ r in Set.Ioi z, ENNReal.ofReal (Real.exp (-(r : ℝ))) ∂lebesgueNNReal ≠ ⊤ := by
    rw [htail]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one _)
  have htotal : ∫⁻ r : ℝ≥0, ENNReal.ofReal (Real.exp (-(r : ℝ))) ∂lebesgueNNReal = 1 := by
    have h := Kallenberg.Internal.LocalTime.lintegral_exp_neg_mul_lebesgueNNReal (α := 1) (by norm_num : (0 : ℝ≥0) < 1)
    simpa using h
  have hcompl : (Set.Ioi z)ᶜ = Set.Iic z := Set.compl_Ioi
  rw [← hcompl, setLIntegral_compl measurableSet_Ioi htail_ne_top, htotal, htail]

/-- For a nonnegative random variable `Z`, integrating `P (r ≤ Z)` against `e^{-r}` gives
`1 - E e^{-Z}`. -/
private lemma lintegral_prob_ge_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ≥0} (hZ : Measurable Z) :
    ∫⁻ r : ℝ≥0, ENNReal.ofReal (Real.exp (-(r : ℝ))) * P {ω | r ≤ Z ω} ∂lebesgueNNReal =
      1 - ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (Z ω : ℝ≥0∞) ∂P := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let f : ℝ≥0 → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-(r : ℝ)))
  let g : ℝ≥0 → Ω → ℝ≥0∞ := fun r ω => ({ω | r ≤ Z ω}.indicator (fun _ => (1 : ℝ≥0∞))) ω
  have hf : Measurable f := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (continuous_neg.comp NNReal.continuous_coe).measurable)
  have hg_meas (r : ℝ≥0) : Measurable (g r) :=
    measurable_const.indicator (measurableSet_le measurable_const hZ)
  have hS : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ Z p.2} :=
    measurableSet_le measurable_fst (hZ.comp measurable_snd)
  have hG_meas : Measurable fun p : ℝ≥0 × Ω => f p.1 * g p.1 p.2 := by
    have hfun : (fun p : ℝ≥0 × Ω => g p.1 p.2) =
        ({p : ℝ≥0 × Ω | p.1 ≤ Z p.2}.indicator (fun _ => (1 : ℝ≥0∞))) := by
      funext p
      by_cases hp : p.1 ≤ Z p.2 <;> simp [g, Set.indicator, hp]
    refine (hf.comp measurable_fst).mul ?_
    rw [hfun]
    exact measurable_const.indicator hS
  calc
    ∫⁻ r : ℝ≥0, f r * P {ω | r ≤ Z ω} ∂lebesgueNNReal
        = ∫⁻ r : ℝ≥0, f r * (∫⁻ ω, g r ω ∂P) ∂lebesgueNNReal := by
          apply lintegral_congr
          intro r
          have hgr : ∫⁻ ω, g r ω ∂P = P {ω | r ≤ Z ω} := by
            dsimp [g]
            rw [lintegral_indicator (measurableSet_le measurable_const hZ), setLIntegral_one]
          rw [hgr]
    _ = ∫⁻ r : ℝ≥0, ∫⁻ ω, f r * g r ω ∂P ∂lebesgueNNReal := by
          apply lintegral_congr
          intro r
          rw [lintegral_const_mul _ (hg_meas r)]
    _ = ∫⁻ ω, ∫⁻ r : ℝ≥0, f r * g r ω ∂lebesgueNNReal ∂P :=
          lintegral_lintegral_swap hG_meas.aemeasurable
    _ = ∫⁻ ω, (1 - Kallenberg.Internal.PointProcesses.expNegENN (Z ω : ℝ≥0∞)) ∂P := by
          apply lintegral_congr
          intro ω
          have hfg : (fun r : ℝ≥0 => f r * g r ω) = (Set.Iic (Z ω)).indicator f := by
            funext r
            by_cases h : r ≤ Z ω <;> simp [g, Set.indicator, h, f]
          rw [hfg, lintegral_indicator measurableSet_Iic]
          exact lintegral_expNeg_Iic (Z ω)
    _ = 1 - ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (Z ω : ℝ≥0∞) ∂P := by
          have hmeasExp : Measurable fun ω => Kallenberg.Internal.PointProcesses.expNegENN (Z ω : ℝ≥0∞) :=
            Kallenberg.Internal.PointProcesses.measurable_expNegENN.comp hZ.coe_nnreal_ennreal
          have hle : ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (Z ω : ℝ≥0∞) ∂P ≤ 1 := by
            calc ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (Z ω : ℝ≥0∞) ∂P
                ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
                  refine lintegral_mono fun ω => Kallenberg.Internal.PointProcesses.expNegENN_le_one _
              _ = 1 := by simp
          have hfin : ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (Z ω : ℝ≥0∞) ∂P ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top hle
          rw [lintegral_sub hmeasExp hfin
            (Eventually.of_forall fun ω => Kallenberg.Internal.PointProcesses.expNegENN_le_one _)]
          simp

/-- The Laplace integral `∫ e^{-r c} dr` over `ℝ≥0` equals `c⁻¹` for `c ≥ 1`. -/
private lemma lintegral_expNeg_mul_eq_inv {c : ℝ≥0∞} (hc : 1 ≤ c) :
    ∫⁻ r : ℝ≥0, Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * c) ∂lebesgueNNReal = c⁻¹ := by
  by_cases htop : c = ⊤
  · subst htop
    rw [ENNReal.inv_top]
    have hae : ∀ᵐ r : ℝ≥0 ∂lebesgueNNReal,
        Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ⊤) = 0 := by
      rw [ae_iff]
      have hset : {r : ℝ≥0 | ¬ Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ⊤) = 0} = {0} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h
          by_contra hr
          have hrpos : 0 < r := pos_iff_ne_zero.mpr hr
          have hr0 : (r : ℝ≥0∞) ≠ 0 := by simpa using hr
          have hmul : (r : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.mul_top hr0
          rw [hmul, Kallenberg.Internal.PointProcesses.expNegENN_top] at h
          exact h rfl
        · rintro rfl
          simp [Kallenberg.Internal.PointProcesses.expNegENN_zero]
      rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
    rw [lintegral_congr_ae hae]
    simp
  · have hc_fin : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal htop
    have hc_ge : (1 : ℝ≥0) ≤ c.toNNReal := by
      have h := hc
      rw [← hc_fin] at h
      exact ENNReal.coe_le_coe.mp (by simpa using h)
    have hαpos : 0 < c.toNNReal := lt_of_lt_of_le zero_lt_one hc_ge
    have hcongr : ∀ r : ℝ≥0, Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * c) =
        ENNReal.ofReal (Real.exp (-(((c.toNNReal * r : ℝ≥0) : ℝ)))) := by
      intro r
      calc
        Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * c)
            = Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * (c.toNNReal : ℝ≥0∞)) := by
              rw [hc_fin]
        _ = Kallenberg.Internal.PointProcesses.expNegENN (((c.toNNReal * r : ℝ≥0) : ℝ≥0∞)) := by
              rw [← ENNReal.coe_mul, mul_comm]
        _ = ENNReal.ofReal (Real.exp (-(((c.toNNReal * r : ℝ≥0) : ℝ)))) := expNegENN_coe _
    calc
      ∫⁻ r : ℝ≥0, Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * c) ∂lebesgueNNReal
          = ∫⁻ r : ℝ≥0, ENNReal.ofReal (Real.exp (-(((c.toNNReal * r : ℝ≥0) : ℝ)))) ∂lebesgueNNReal := by
            apply lintegral_congr
            intro r
            exact hcongr r
      _ = ∫⁻ r : ℝ≥0, ENNReal.ofReal
            (Real.exp (-((c.toNNReal : ℝ) * (r : ℝ)))) ∂lebesgueNNReal := by
            apply lintegral_congr
            intro r
            rw [NNReal.coe_mul]
      _ = (c.toNNReal : ℝ≥0∞)⁻¹ :=
            Kallenberg.Internal.LocalTime.lintegral_exp_neg_mul_lebesgueNNReal hαpos
      _ = c⁻¹ := by rw [hc_fin]

/-- The probability that a Poisson point process has no point in `[0, r) × A` is
`exp(-r ν A)`. -/
private lemma measure_void_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure (ℝ≥0 × CadlagPath ℝ)} {ν : Measure (CadlagPath ℝ)} [SFinite ν]
    (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod ν) P)
    (A : Set (CadlagPath ℝ)) (hA : MeasurableSet A) (r : ℝ≥0) :
    P {ω | ξ ω (Set.Iio r ×ˢ A) = 0} =
      Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ν A) := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let B : Set (ℝ≥0 × CadlagPath ℝ) := Set.Iio r ×ˢ A
  have hB : MeasurableSet B := measurableSet_Iio.prod hA
  have hset : {ω : Ω | ξ ω B = 0} = ({ω : Ω | 0 < ξ ω B})ᶜ := by
    ext ω
    simp [not_lt]
  have hmeas_pos : MeasurableSet {ω : Ω | 0 < ξ ω B} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe hB).comp hξ.measurable)
  rw [hset, measure_compl hmeas_pos (by finiteness), measure_univ,
    Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ hB,
    Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_expNegENN,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (Kallenberg.Internal.PointProcesses.expNegENN_le_one _)]
  congr 1
  rw [Measure.prod_prod]
  congr 1
  have hIic : Set.Iic r \ {r} = Set.Iio r := by
    ext s
    simp [lt_iff_le_and_ne]
  rw [← hIic, measure_sdiff (by simp) (measurableSet_singleton r).nullMeasurableSet
    (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]; exact ENNReal.zero_ne_top),
    Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton, tsub_zero]

/-- If `B'` and `L'` have continuous paths and are adapted, then for every level `j ≥ 0` the
local time of `B'` at the hitting time of `j` is measurable. -/
private lemma measurable_L_hitting_of_continuous {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {B' L' : ℝ≥0 → Ω → ℝ}
    (hB' : StronglyAdapted 𝓕 B') (hB'c : ∀ ω, Continuous fun t ↦ B' t ω)
    (hL' : StronglyAdapted 𝓕 L') (hL'c : ∀ ω, Continuous fun t ↦ L' t ω)
    (j : ℝ≥0) :
    Measurable fun ω ↦ L' ((hittingPos B' {(j : ℝ)} ω).untopD 0) ω := by
  have hB_ad : Adapted 𝓕 B' := hB'.adapted
  have hτ : IsStoppingTime 𝓕 (hittingPos B' {(j : ℝ)}) := by
    have h1 := Kallenberg.isWeaklyOptional_iff.1
      (Kallenberg.isWeaklyOptional_hittingPos_of_isClosed hB_ad hB'c
        (isClosed_singleton (x := (j : ℝ))))
    rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at h1
  have hτmeas : Measurable fun ω ↦ (hittingPos B' {(j : ℝ)} ω).untopD 0 :=
    Kallenberg.Internal.Feller.measurable_untopD_of_isStoppingTime hτ
  have hL'joint : Measurable fun p : ℝ≥0 × Ω ↦ L' p.1 p.2 :=
    Kallenberg.Internal.Feller.measurable_uncurry_of_isRightContinuous
      (fun t ↦ (hL' t).measurable.mono (𝓕.le t) le_rfl)
      (fun ω ↦ (hL'c ω).isRightContinuous)
  exact hL'joint.comp (hτmeas.prodMk measurable_id)

/-- If `B'` and `L'` have continuous paths and are adapted, then the local time of `B'` at the
hitting time of any level is measurable. -/
private lemma measurable_Z_of_continuous {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {B' L' : ℝ≥0 → Ω → ℝ}
    (hB' : StronglyAdapted 𝓕 B') (hB'c : ∀ ω, Continuous fun t ↦ B' t ω)
    (hL' : StronglyAdapted 𝓕 L') (hL'c : ∀ ω, Continuous fun t ↦ L' t ω)
    (j : ℝ≥0) :
    Measurable fun ω ↦ (L' ((hittingPos B' {(j : ℝ)} ω).untopD 0) ω).toNNReal :=
  measurable_real_toNNReal.comp (measurable_L_hitting_of_continuous hB' hB'c hL' hL'c j)

/-- The ENNReal exponential of a nonnegative real number is the real exponential. -/
private lemma expNegENN_ofReal_eq (x : ℝ) (hx : 0 ≤ x) :
    Kallenberg.Internal.PointProcesses.expNegENN (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg]
  congr 1
  simp [ENNReal.expNeg, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

/-- Multiplying `e^{-r}` by `e^{-r c}` gives `e^{-r (1 + c)}` in `[0, ∞]`. -/
private lemma weight_mul_expNegENN_eq (r : ℝ≥0) (c : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-(r : ℝ))) * Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * c) =
      Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * (1 + c)) := by
  rw [← expNegENN_coe r, ← Kallenberg.Internal.PointProcesses.expNegENN_add]
  congr 1
  rw [mul_add, mul_one]

/-- `(1 + 2 j)⁻¹` in `[0, ∞]`, with `j : ℝ≥0`. -/
private lemma ofReal_inv_one_add_two_mul (j : ℝ≥0) :
    ENNReal.ofReal ((1 + 2 * (j : ℝ))⁻¹) = ((1 + 2 * j : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have hpos : 0 < (1 : ℝ) + 2 * (j : ℝ) := by positivity
  rw [ENNReal.ofReal_inv_of_pos hpos]
  congr 1
  rw [ENNReal.coe_nnreal_eq]
  push_cast
  rfl

/-- `(1 + x)⁻¹` in `[0, ∞]`, with `x : ℝ≥0`. -/
private lemma ofReal_inv_one_add_nnreal (x : ℝ≥0) :
    ENNReal.ofReal ((1 + (x : ℝ))⁻¹) = ((1 + x : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have hpos : 0 < (1 : ℝ) + (x : ℝ) := by positivity
  rw [ENNReal.ofReal_inv_of_pos hpos]
  congr 1
  rw [ENNReal.coe_nnreal_eq]
  push_cast
  rfl

/-- `1 - (1 + 2j)⁻¹` in `[0, ∞]`, as a real difference. -/
private lemma one_sub_inv_one_add_two_mul (j : ℝ≥0) :
    (1 : ℝ≥0∞) - ((1 + 2 * j : ℝ≥0) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal (1 - (1 + 2 * (j : ℝ))⁻¹) := by
  rw [← ofReal_inv_one_add_two_mul j, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]

/-- Real algebra: `2h/(1+2h) ≤ 1/(1+x)` gives `x ≤ 1/(2h)`. -/
private lemma real_le_inv_two_mul_of_div_le {x h : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hineq : (2 * h) / (1 + 2 * h) ≤ 1 / (1 + x)) : x ≤ (2 * h)⁻¹ := by
  have h1 : 0 < 1 + 2 * h := by linarith
  have h2 : 0 < 1 + x := by linarith
  have h3 : 0 < 2 * h := by linarith
  rw [div_le_div_iff₀ h1 h2] at hineq
  have h4 : x * (2 * h) ≤ 1 := by nlinarith
  rw [inv_eq_one_div, le_div_iff₀ h3]
  exact h4

/-- Real algebra: `1/(1+x) ≤ 2k/(1+2k)` gives `1/(2k) ≤ x`. -/
private lemma inv_two_mul_le_of_inv_le {x k : ℝ} (hx : 0 ≤ x) (hk : 0 < k)
    (hineq : (1 + x)⁻¹ ≤ (2 * k) / (1 + 2 * k)) : (2 * k)⁻¹ ≤ x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + 2 * k := by linarith
  have h3 : 0 < 2 * k := by linarith
  rw [inv_eq_one_div] at hineq
  rw [div_le_div_iff₀ h1 h2] at hineq
  have h4 : 1 ≤ x * (2 * k) := by nlinarith
  rw [inv_eq_one_div, div_le_iff₀ h3]
  exact h4

/-- If `1/(2k) ≤ x` for all `k > h`, then `1/(2h) ≤ x`. -/
private lemma inv_two_mul_le_of_forall {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (hineq : ∀ k : ℝ≥0, h < (k : ℝ) → (2 * (k : ℝ))⁻¹ ≤ x) :
    (2 * h)⁻¹ ≤ x := by
  by_contra hlt
  rw [not_le] at hlt
  have hxpos : 0 < x := by
    by_contra hx0
    have hxzero : x = 0 := le_antisymm (le_of_not_gt hx0) hx
    let k0 : ℝ≥0 := NNReal.mk (h + 1) (le_of_lt (by linarith : 0 < h + 1))
    have hk0val : (k0 : ℝ) = h + 1 := NNReal.coe_mk _ _
    have hk0 : h < (k0 : ℝ) := by rw [hk0val]; linarith
    have hlow := hineq k0 hk0
    rw [hxzero] at hlow
    have hk0pos : 0 < (k0 : ℝ) := by rw [hk0val]; linarith
    have : 0 < (2 * (k0 : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hprod : x * (2 * h) < 1 := by
    have hpos2h : 0 < 2 * h := by linarith
    have := mul_lt_mul_of_pos_right hlt hpos2h
    rwa [inv_mul_cancel₀ hpos2h.ne'] at this
  have hkx : h < (2 * x)⁻¹ := by
    have hpos2x : 0 < 2 * x := by linarith
    rw [inv_eq_one_div, lt_div_iff₀ hpos2x]
    nlinarith
  let kreal : ℝ := (h + (2 * x)⁻¹) / 2
  have hk_gt_real : h < kreal := by dsimp [kreal]; linarith
  have hk_lt_real : kreal < (2 * x)⁻¹ := by dsimp [kreal]; linarith
  have hkreal_pos : 0 < kreal := by linarith
  let k : ℝ≥0 := NNReal.mk kreal (le_of_lt hkreal_pos)
  have hkval : (k : ℝ) = kreal := NNReal.coe_mk _ _
  have hk_gt : h < (k : ℝ) := by rw [hkval]; exact hk_gt_real
  have hlow := hineq k hk_gt
  have hk_lt : (k : ℝ) < (2 * x)⁻¹ := by rw [hkval]; exact hk_lt_real
  have hx_lt : x < (2 * (k : ℝ))⁻¹ := by
    have hkpos : 0 < (k : ℝ) := by rw [hkval]; exact hkreal_pos
    have hpos2x : 0 < 2 * x := by linarith
    have hprod2 : (k : ℝ) * (2 * x) < 1 := by
      have := mul_lt_mul_of_pos_right hk_lt hpos2x
      rwa [inv_mul_cancel₀ hpos2x.ne'] at this
    rw [inv_eq_one_div, lt_div_iff₀ (by linarith : 0 < 2 * (k : ℝ))]
    nlinarith
  linarith

/-- The hitting time of a level for a process and for a path with the same values coincide. -/
private lemma hittingPos_eq_posHit_of_eq {Ω : Type*} {X Y : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ t, X t ω = Y t ω) (y : ℝ) :
    hittingPos X {y} ω = posHit (fun t => Y t ω) y := by
  have hset : {t : ℝ≥0 | 0 < t ∧ X t ω ∈ ({y} : Set ℝ)} =
      {t : ℝ≥0 | 0 < t ∧ Y t ω = y} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact and_congr_right fun _ => by rw [h t]
  simp only [hittingPos, posHit]
  rw [hset]

/-- [kallenberg2021], Lemma 29.16: under the normalized excursion law `ν` of Brownian motion, the
set of the excursions `u` with `sup_t u_t > h` has the measure `(2 h)⁻¹`, for every `h > 0`. -/
theorem measure_exists_lt_of_isBrownianExcursionLaw {ν : Measure (CadlagPath ℝ)}
    (hν : IsBrownianExcursionLaw ν) {h : ℝ≥0} (hh : 0 < h) :
    ν {u ∈ excursionPaths 0 | ∃ t, (h : ℝ) < u.1 t} = (2 * h : ℝ≥0∞)⁻¹ := by
  classical
  have htarget : {u ∈ excursionPaths 0 | ∃ t, (h : ℝ) < u.1 t} =
      excursionPaths 0 ∩ heightSet h := by
    ext u
    simp [heightSet]
  rw [htarget, measure_inter_excursionPaths hν (heightSet h)]
  rcases hν with ⟨Ω, m, P, 𝓕, X, L, c, hP, h𝓕rc, h𝓕, hX, hL0, hEL⟩
  have : IsProbabilityMeasure P := hP
  have : 𝓕.IsRightContinuous := h𝓕rc
  let B : ℝ≥0 → Ω → ℝ := fun t ω => (X ω).1 t
  have hX' : IsFiltrationBrownianReal 𝓕 P B := hX
  have hL0' : IsSemimartingaleLocalTime 𝓕 P B 0 L := hL0
  have hA_meas : MeasurableSet (heightSet h) := measurableSet_heightSet h
  obtain ⟨B', hB'strong, hB'cont, hBB'⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕
      hX'.hasIndepFutureIncrements.adapted.stronglyAdapted hX'.isBrownianReal.cont
  obtain ⟨L', hL'strong, hL'cont, hLL'⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕
      hEL.adapted.stronglyAdapted hEL.ae_continuous
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hEL.exists_isExcursionPointProcess
  have hP' : IsProbabilityMeasure P' := by
    rw [MeasureTheory.isProbabilityMeasure_iff]
    have hmap : (Measure.map π P') Set.univ = P Set.univ := by
      rw [hξ.measurePreserving.map_eq]
    rw [Measure.map_apply hξ.measurePreserving.measurable MeasurableSet.univ] at hmap
    simpa using hmap
  have : IsProbabilityMeasure P' := hP'
  have : SigmaFinite ν := hξ.sigmaFinite
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hgoodP : ∀ᵐ ω ∂P,
      Continuous (X ω).1 ∧ (X ω).1 0 = 0 ∧ (∀ c : ℝ, ∃ t : ℝ≥0, c < (X ω).1 t) ∧
      Monotone (fun t => L t ω) ∧ Continuous (fun t => L t ω) ∧ L 0 ω = 0 ∧
      (pathMeasure fun t => L t ω).support = closure ((X ω).timesAt 0) ∧
      (∀ t, B t ω = B' t ω) ∧ (∀ t, L t ω = L' t ω) ∧
      terminalValue L ω = ⊤ := by
    filter_upwards [hX'.isBrownianReal.cont, hX'.isBrownianReal.eval_zero_ae_eq_zero,
      Kallenberg.Internal.FunctionalConvergence.ae_forall_exists_gt_of_isBrownianReal hX'.isBrownianReal,
      hEL.ae_monotone, hEL.ae_continuous, hEL.ae_zero, hEL.ae_support_eq,
      hBB', hLL',
      Kallenberg.Internal.LocalTime.terminal_top h𝓕 hX'.isBrownianReal hX'.hasIndepFutureIncrements hL0']
      with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hgoodP' : ∀ᵐ ω ∂P',
      Continuous (X (π ω)).1 ∧ (X (π ω)).1 0 = 0 ∧
      (∀ c : ℝ, ∃ t : ℝ≥0, c < (X (π ω)).1 t) ∧
      Monotone (fun t => L t (π ω)) ∧ Continuous (fun t => L t (π ω)) ∧ L 0 (π ω) = 0 ∧
      (pathMeasure fun t => L t (π ω)).support = closure ((X (π ω)).timesAt 0) ∧
      (∀ t, B t (π ω) = B' t (π ω)) ∧ (∀ t, L t (π ω) = L' t (π ω)) ∧
      terminalValue L (π ω) = ⊤ :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hgoodP
  have hξeq : ∀ᵐ ω ∂P', ξ ω = (X (π ω)).excursionPointMeasure 0 (fun t => L t (π ω)) := by
    filter_upwards [hgoodP', hξ.ae_restrict_eq] with ω hω hrestrict
    obtain ⟨hxcont, hx0, hxgt, hmono, hLcont, hLzero, hsupp, hB'eq, hL'eq, hterm⟩ := hω
    have hset : {s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} = Set.univ := by
      ext s; simp [hterm]
    rw [hset, Set.univ_prod_univ, Measure.restrict_univ] at hrestrict
    exact hrestrict
  let Z : ℝ≥0 → Ω → ℝ≥0 := fun j ω =>
    (L' ((hittingPos B' {(j : ℝ)} ω).untopD 0) ω).toNNReal
  have hZmeas : ∀ j : ℝ≥0, Measurable (Z j) := fun j =>
    measurable_Z_of_continuous hB'strong hB'cont hL'strong hL'cont j
  have hsub_h_ae (r : ℝ≥0) :
      ∀ᵐ ω ∂P', ω ∈ {ω | r ≤ Z h (π ω)} →
        ω ∈ {ω | ξ ω (Set.Iio r ×ˢ heightSet h) = 0} := by
    filter_upwards [hgoodP', hξeq] with ω hω hξω hmem
    obtain ⟨hxcont, hx0, hxgt, hmono, hLcont, hLzero, hsupp, hB'eq, hL'eq, hterm⟩ := hω
    have hB'eq' : ∀ t, (X (π ω)).1 t = B' t (π ω) := fun t => hB'eq t
    have hhit : hittingPos B' {(h : ℝ)} (π ω) = posHit (fun t => (X (π ω)).1 t) (h : ℝ) :=
      hittingPos_eq_posHit_of_eq (X := B') (Y := fun t _ => (X (π ω)).1 t) (ω := π ω)
        (fun t => (hB'eq' t).symm) (h : ℝ)
    have hZval : Z h (π ω) =
        ((fun t => L t (π ω)) ((posHit (fun t => (X (π ω)).1 t) (h : ℝ)).untopD 0)).toNNReal := by
      dsimp [Z]
      rw [hhit]
      exact congrArg Real.toNNReal (hL'eq _).symm
    have hmem' : r ≤ ((fun t => L t (π ω)) ((posHit (fun t => (X (π ω)).1 t) (h : ℝ)).untopD 0)).toNNReal := by
      rwa [hZval] at hmem
    have hvoid : (X (π ω)).excursionPointMeasure 0 (fun t => L t (π ω))
        (Set.Iio r ×ˢ heightSet h) = 0 := by
      apply excursionPointMeasure_eq_zero_of_forall
      · exact measurableSet_Iio.prod hA_meas
      · intro s hs
        rintro ⟨hlabel, hmemA⟩
        exact not_mem_heightSet_of_label_lt hxcont hmono hLcont hsupp hh hs hlabel hmem' hmemA
    simpa [hξω] using hvoid
  have hsub_k_ae (r : ℝ≥0) (k : ℝ≥0) (hhk : h < k) :
      ∀ᵐ ω ∂P', ω ∈ {ω | ξ ω (Set.Iio r ×ˢ heightSet h) = 0} →
        ω ∈ {ω | r ≤ Z k (π ω)} := by
    filter_upwards [hgoodP', hξeq] with ω hω hξω hmem
    obtain ⟨hxcont, hx0, hxgt, hmono, hLcont, hLzero, hsupp, hB'eq, hL'eq, hterm⟩ := hω
    have hB'eq' : ∀ t, (X (π ω)).1 t = B' t (π ω) := fun t => hB'eq t
    have hhit : hittingPos B' {(k : ℝ)} (π ω) = posHit (fun t => (X (π ω)).1 t) (k : ℝ) :=
      hittingPos_eq_posHit_of_eq (X := B') (Y := fun t _ => (X (π ω)).1 t) (ω := π ω)
        (fun t => (hB'eq' t).symm) (k : ℝ)
    have hZval : Z k (π ω) =
        ((fun t => L t (π ω)) ((posHit (fun t => (X (π ω)).1 t) (k : ℝ)).untopD 0)).toNNReal := by
      dsimp [Z]
      rw [hhit]
      exact congrArg Real.toNNReal (hL'eq _).symm
    have hzero : (X (π ω)).excursionPointMeasure 0 (fun t => L t (π ω))
        (Set.Iio r ×ˢ heightSet h) = 0 := by
      simpa [hξω] using hmem
    have hkpos : 0 < (k : ℝ) := by
      exact_mod_cast (hh.trans hhk)
    have hfin : posHit (fun t => (X (π ω)).1 t) (k : ℝ) ≠ ⊤ :=
      posHit_ne_top_of_exists_gt hxcont hx0 hkpos (hxgt (k : ℝ))
    have hle : r ≤ ((fun t => L t (π ω)) ((posHit (fun t => (X (π ω)).1 t) (k : ℝ)).untopD 0)).toNNReal := by
      refine hitting_le_of_void hxcont hx0 hmono hLcont hsupp hh hhk ?_ hfin
      intro s hs hand
      exact (not_mem_of_excursionPointMeasure_eq_zero (x := X (π ω)) (fun t => L t (π ω))
        (measurableSet_Iio.prod hA_meas) hzero hs) hand
    simpa [hZval] using hle
  have hmeas_void (r : ℝ≥0) :
      P' {ω | ξ ω (Set.Iio r ×ˢ heightSet h) = 0} =
        Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ν (heightSet h)) :=
    measure_void_eq hξ.isPoissonProcess (heightSet h) hA_meas r
  have hle_h_seq (r : ℝ≥0) :
      P' {ω | r ≤ Z h (π ω)} ≤
        Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ν (heightSet h)) := by
    calc
      P' {ω | r ≤ Z h (π ω)} ≤ P' {ω | ξ ω (Set.Iio r ×ˢ heightSet h) = 0} :=
        measure_mono_ae (hsub_h_ae r)
      _ = _ := hmeas_void r
  have hle_k_seq (r : ℝ≥0) (k : ℝ≥0) (hhk : h < k) :
      Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ν (heightSet h)) ≤
        P' {ω | r ≤ Z k (π ω)} := by
    rw [← hmeas_void r]
    exact measure_mono_ae (hsub_k_ae r k hhk)
  have hZint_P : ∀ (j : ℝ≥0), 0 < j →
      ∫⁻ ω : Ω, Kallenberg.Internal.PointProcesses.expNegENN (Z j ω : ℝ≥0∞) ∂P =
        ((1 + 2 * j : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    intro j hj
    have htrans := Kallenberg.Internal.LocalTime.TanakaTransform.transform
      (H := (j : ℝ)) h𝓕 hX' (by exact_mod_cast hj) {0}
      (by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst x
        exact ⟨le_rfl, NNReal.coe_nonneg j⟩)
      (fun _ : ℝ => 1) (fun _ : ℝ => 1)
      (by intro x hx; norm_num)
      (by intro x hx; norm_num)
      (by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst x
        simp)
      (L := fun _ : ℝ => L)
      (by
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst x
        simpa using hL0')
    have hint_eq : ∫ ω : Ω, Real.exp (-(L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω)) ∂P =
        (1 + 2 * (j : ℝ))⁻¹ := by
      have h := htrans.2
      simpa [Finset.sum_singleton] using h
    have hRmeas : Measurable fun ω : Ω =>
        Real.exp (-(L' ((hittingPos B' {(j : ℝ)} ω).untopD 0) ω)) :=
      Real.continuous_exp.measurable.comp
        (continuous_neg.measurable.comp
          (measurable_L_hitting_of_continuous hB'strong hB'cont hL'strong hL'cont j))
    have hhit_ae : ∀ᵐ ω ∂P,
        hittingPos B' {(j : ℝ)} ω = hittingPos B {(j : ℝ)} ω := by
      filter_upwards [hgoodP] with ω hω
      obtain ⟨hxcont, hx0, hxgt, hmono, hLcont, hLzero, hsupp, hB'eq, hL'eq, hterm⟩ := hω
      rw [hittingPos_eq_posHit_of_eq (X := B') (Y := B) (fun t => (hB'eq t).symm) (j : ℝ)]
      exact (hittingPos_eq_posHit_of_eq (X := B) (Y := B) (fun _ => rfl) (j : ℝ)).symm
    have hR_ae : (fun ω : Ω =>
          Real.exp (-(L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω))) =ᵐ[P]
        fun ω : Ω => Real.exp (-(L' ((hittingPos B' {(j : ℝ)} ω).untopD 0) ω)) := by
      filter_upwards [hgoodP, hhit_ae] with ω hω hhit
      obtain ⟨hxcont, hx0, hxgt, hmono, hLcont, hLzero, hsupp, hB'eq, hL'eq, hterm⟩ := hω
      rw [hhit]
      congr 2
      exact hL'eq _
    have hbound : ∀ᵐ ω ∂P,
        ‖Real.exp (-(L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω))‖ ≤ 1 := by
      filter_upwards [hgoodP] with ω hω
      obtain ⟨hxcont, hx0, hxgt, hmono, hLcont, hLzero, hsupp, hB'eq, hL'eq, hterm⟩ := hω
      have hnonneg : (0 : ℝ) ≤ L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω := by
        have h0 : L 0 ω ≤ L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω :=
          hmono (show (0 : ℝ≥0) ≤ _ from zero_le)
        rwa [hLzero] at h0
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hIntegrable : Integrable
        (fun ω : Ω => Real.exp (-(L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω))) P :=
      Integrable.of_bound (hRmeas.aestronglyMeasurable.congr hR_ae.symm) 1 hbound
    have hZ_ae : ∀ᵐ ω ∂P, Kallenberg.Internal.PointProcesses.expNegENN (Z j ω : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-(L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω))) := by
      filter_upwards [hgoodP, hhit_ae] with ω hω hhit
      obtain ⟨hxcont, hx0, hxgt, hmono, hLcont, hLzero, hsupp, hB'eq, hL'eq, hterm⟩ := hω
      have hnonneg : (0 : ℝ) ≤ L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω := by
        have h0 : L 0 ω ≤ L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω :=
          hmono (show (0 : ℝ≥0) ≤ _ from zero_le)
        rwa [hLzero] at h0
      dsimp [Z]
      rw [hhit]
      have hLval : L' ((hittingPos B {(j : ℝ)} ω).untopD 0) ω =
          L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω := (hL'eq _).symm
      rw [hLval, ENNReal.ofNNReal_toNNReal, expNegENN_ofReal_eq _ hnonneg]
    calc
      ∫⁻ ω : Ω, Kallenberg.Internal.PointProcesses.expNegENN (Z j ω : ℝ≥0∞) ∂P
          = ∫⁻ ω : Ω, ENNReal.ofReal
              (Real.exp (-(L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω))) ∂P :=
            lintegral_congr_ae hZ_ae
      _ = ENNReal.ofReal
            (∫ ω : Ω, Real.exp (-(L ((hittingPos B {(j : ℝ)} ω).untopD 0) ω)) ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hIntegrable
              (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal ((1 + 2 * (j : ℝ))⁻¹) := by rw [hint_eq]
      _ = ((1 + 2 * j : ℝ≥0) : ℝ≥0∞)⁻¹ := ofReal_inv_one_add_two_mul j
  have hZint (j : ℝ≥0) (hj : 0 < j) :
      ∫⁻ ω : Ω', Kallenberg.Internal.PointProcesses.expNegENN (Z j (π ω) : ℝ≥0∞) ∂P' =
        ((1 + 2 * j : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    have hcomp_meas : Measurable fun ω : Ω =>
        Kallenberg.Internal.PointProcesses.expNegENN (Z j ω : ℝ≥0∞) :=
      Kallenberg.Internal.PointProcesses.measurable_expNegENN.comp (hZmeas j).coe_nnreal_ennreal
    have hpull : ∫⁻ ω : Ω', Kallenberg.Internal.PointProcesses.expNegENN (Z j (π ω) : ℝ≥0∞) ∂P' =
        ∫⁻ ω : Ω, Kallenberg.Internal.PointProcesses.expNegENN (Z j ω : ℝ≥0∞) ∂P := by
      have h := lintegral_map (μ := P')
        (f := fun ω : Ω => Kallenberg.Internal.PointProcesses.expNegENN (Z j ω : ℝ≥0∞))
        (g := π) hcomp_meas hξ.measurePreserving.measurable
      rw [hξ.measurePreserving.map_eq] at h
      exact h.symm
    rw [hpull]
    exact hZint_P j hj
  have hSint_h :
      ∫⁻ r : ℝ≥0, ENNReal.ofReal (Real.exp (-(r : ℝ))) * P' {ω | r ≤ Z h (π ω)} ∂lebesgueNNReal =
        (1 : ℝ≥0∞) - ((1 + 2 * h : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [lintegral_prob_ge_eq (Z := fun ω => Z h (π ω))
      ((hZmeas h).comp hξ.measurePreserving.measurable), hZint h hh]
  have hSint_k (k : ℝ≥0) (hk : 0 < k) :
      ∫⁻ r : ℝ≥0, ENNReal.ofReal (Real.exp (-(r : ℝ))) * P' {ω | r ≤ Z k (π ω)} ∂lebesgueNNReal =
        (1 : ℝ≥0∞) - ((1 + 2 * k : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [lintegral_prob_ge_eq (Z := fun ω => Z k (π ω))
      ((hZmeas k).comp hξ.measurePreserving.measurable), hZint k hk]
  let M : ℝ≥0∞ := ∫⁻ r : ℝ≥0, ENNReal.ofReal (Real.exp (-(r : ℝ))) *
      Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ν (heightSet h)) ∂lebesgueNNReal
  have hM_eq : M = (1 + ν (heightSet h))⁻¹ := by
    dsimp [M]
    have hcongr : (fun r : ℝ≥0 => ENNReal.ofReal (Real.exp (-(r : ℝ))) *
        Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * ν (heightSet h))) =
        fun r : ℝ≥0 => Kallenberg.Internal.PointProcesses.expNegENN ((r : ℝ≥0∞) * (1 + ν (heightSet h))) := by
      funext r
      exact weight_mul_expNegENN_eq r (ν (heightSet h))
    rw [hcongr]
    exact lintegral_expNeg_mul_eq_inv (c := 1 + ν (heightSet h)) (le_add_right (le_refl 1))
  have hM_upper : (1 : ℝ≥0∞) - ((1 + 2 * h : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ M := by
    rw [← hSint_h]
    dsimp [M]
    refine lintegral_mono fun r => ?_
    exact mul_le_mul_of_nonneg_left (hle_h_seq r) (by positivity)
  have hM_lower (k : ℝ≥0) (hhk : h < k) :
      M ≤ (1 : ℝ≥0∞) - ((1 + 2 * k : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [← hSint_k k (hh.trans hhk)]
    dsimp [M]
    refine lintegral_mono fun r => ?_
    exact mul_le_mul_of_nonneg_left (hle_k_seq r k hhk) (by positivity)
  have hM_pos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) - ((1 + 2 * h : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [tsub_pos_iff_lt, ENNReal.inv_lt_one]
    have h2h : (0 : ℝ≥0) < 2 * h := mul_pos (by norm_num) hh
    have h1 : (1 : ℝ≥0) < 1 + 2 * h := by
      simpa using add_lt_add_left h2h (1 : ℝ≥0)
    simpa using (ENNReal.coe_lt_coe.mpr h1 : (1 : ℝ≥0∞) < ((1 + 2 * h : ℝ≥0) : ℝ≥0∞))
  have hνA_ne_top : ν (heightSet h) ≠ ⊤ := by
    intro htop
    have hM_zero : M = 0 := by
      rw [hM_eq, htop]
      simp
    have := hM_upper
    rw [hM_zero] at this
    exact (not_le_of_gt hM_pos) this
  let x : ℝ≥0 := (ν (heightSet h)).toNNReal
  have hxA : (x : ℝ≥0∞) = ν (heightSet h) := ENNReal.coe_toNNReal hνA_ne_top
  have hupper_enn : (1 : ℝ≥0∞) - ((1 + 2 * h : ℝ≥0) : ℝ≥0∞)⁻¹ ≤
      ((1 + x : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    have h1 : ((1 + x : ℝ≥0) : ℝ≥0∞) = 1 + ν (heightSet h) := by
      rw [ENNReal.coe_add, ENNReal.coe_one, hxA]
    rw [h1, ← hM_eq]
    exact hM_upper
  have hupper_real : 1 - (1 + 2 * (h : ℝ))⁻¹ ≤ (1 + (x : ℝ))⁻¹ := by
    have hleft : (1 : ℝ≥0∞) - ((1 + 2 * h : ℝ≥0) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (1 - (1 + 2 * (h : ℝ))⁻¹) := one_sub_inv_one_add_two_mul h
    have hright : ((1 + x : ℝ≥0) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((1 + (x : ℝ))⁻¹) :=
      (ofReal_inv_one_add_nnreal x).symm
    rw [hleft, hright] at hupper_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (1 + (x : ℝ))⁻¹)).mp hupper_enn
  have hx_le : (x : ℝ) ≤ (2 * (h : ℝ))⁻¹ := by
    have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
    have hxR : 0 ≤ (x : ℝ) := NNReal.coe_nonneg x
    have hleft_eq : 1 - (1 + 2 * (h : ℝ))⁻¹ = (2 * (h : ℝ)) / (1 + 2 * (h : ℝ)) := by
      have hpos : (0 : ℝ) < 1 + 2 * (h : ℝ) := by linarith
      field_simp [hpos.ne']
      ring
    rw [hleft_eq, inv_eq_one_div] at hupper_real
    exact real_le_inv_two_mul_of_div_le hhR hxR hupper_real
  have hlower_enn (k : ℝ≥0) (hhk : h < k) :
      ((1 + x : ℝ≥0) : ℝ≥0∞)⁻¹ ≤
        (1 : ℝ≥0∞) - ((1 + 2 * k : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    have h1 : ((1 + x : ℝ≥0) : ℝ≥0∞) = 1 + ν (heightSet h) := by
      rw [ENNReal.coe_add, ENNReal.coe_one, hxA]
    rw [h1, ← hM_eq]
    exact hM_lower k hhk
  have hlower_real (k : ℝ≥0) (hhk : h < k) :
      (1 + (x : ℝ))⁻¹ ≤ (2 * (k : ℝ)) / (1 + 2 * (k : ℝ)) := by
    have hle := hlower_enn k hhk
    have hleft : ((1 + x : ℝ≥0) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((1 + (x : ℝ))⁻¹) :=
      (ofReal_inv_one_add_nnreal x).symm
    have hright : (1 : ℝ≥0∞) - ((1 + 2 * k : ℝ≥0) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (1 - (1 + 2 * (k : ℝ))⁻¹) := one_sub_inv_one_add_two_mul k
    rw [hleft, hright] at hle
    have htarget : 1 - (1 + 2 * (k : ℝ))⁻¹ = (2 * (k : ℝ)) / (1 + 2 * (k : ℝ)) := by
      have hpos : (0 : ℝ) < 1 + 2 * (k : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := NNReal.coe_nonneg k
        linarith
      field_simp [hpos.ne']
      ring
    rw [htarget] at hle
    have hq : 0 ≤ (2 * (k : ℝ)) / (1 + 2 * (k : ℝ)) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := NNReal.coe_nonneg k
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hq).mp hle
  have hx_ge : (2 * (h : ℝ))⁻¹ ≤ (x : ℝ) := by
    have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
    have hxR : 0 ≤ (x : ℝ) := NNReal.coe_nonneg x
    refine inv_two_mul_le_of_forall (h := (h : ℝ)) (x := (x : ℝ)) hhR hxR ?_
    intro k hk
    have hk0 : 0 < (k : ℝ) := hhR.trans hk
    have hkNN : h < k := by exact_mod_cast hk
    exact inv_two_mul_le_of_inv_le hxR hk0 (hlower_real k hkNN)
  have hx_eq : (x : ℝ) = (2 * (h : ℝ))⁻¹ := le_antisymm hx_le hx_ge
  have hx_nn : x = (2 * h : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    rw [hx_eq, NNReal.coe_inv, NNReal.coe_mul]
    norm_num
  have hcoe_mul : ((2 * h : ℝ≥0) : ℝ≥0∞) = (2 * h : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    norm_num
  calc
    ν (heightSet h) = (x : ℝ≥0∞) := hxA.symm
    _ = ((2 * h : ℝ≥0) : ℝ≥0∞)⁻¹ := by
          have h2h_ne : (2 * h : ℝ≥0) ≠ 0 := mul_ne_zero (by norm_num) hh.ne'
          rw [hx_nn, ENNReal.coe_inv h2h_ne]
    _ = (2 * h : ℝ≥0∞)⁻¹ := by rw [hcoe_mul]

end Kallenberg.Internal.LocalTime
