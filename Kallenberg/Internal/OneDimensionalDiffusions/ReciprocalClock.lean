/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
public import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
public import Kallenberg.Internal.OneDimensionalDiffusions.RateSubstitution
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.MetricSpace.Basic

/-! # Auxiliary results: Inverse substitution up to a singular level

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.

* `ReciprocalClock.change`: up to the singular debut, the inverse of the reciprocal-square clock
  increases the original time by the integral of the squared coefficient along the inverse path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.LocalTime
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ReciprocalClock

/-- The inverse of the squared extended norm of a real number is nonzero. -/
private lemma inv_enorm_sq_ne_zero (x : ℝ) : (‖x‖ₑ ^ 2)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top enorm_ne_top)

/-- The density of the reciprocal square measure is measurable when the coefficient is. -/
private lemma measurable_reciprocalDensity {σ : ℝ → ℝ} (hs : Measurable σ) :
    Measurable fun y : ℝ => (‖σ y‖ₑ ^ 2)⁻¹ :=
  (hs.enorm.pow_const 2).inv

/-- The reciprocal square measure of a measurable coefficient is nonzero. -/
private lemma reciprocalSquareMeasure_ne_zero {σ : ℝ → ℝ} (hs : Measurable σ) :
    reciprocalSquareMeasure σ ≠ 0 := by
  intro h0
  have hmeas : Measurable fun y : ℝ => (‖σ y‖ₑ ^ 2)⁻¹ := measurable_reciprocalDensity hs
  have hint : ∫⁻ y, (‖σ y‖ₑ ^ 2)⁻¹ ∂volume = 0 := by
    have h := congrArg (fun ν : Measure ℝ => ν Set.univ) h0
    simpa [reciprocalSquareMeasure, withDensity_apply _ MeasurableSet.univ] using h
  have hae : (fun y : ℝ => (‖σ y‖ₑ ^ 2)⁻¹) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff hmeas).1 hint
  have hne : ∀ᵐ y : ℝ ∂volume, (‖σ y‖ₑ ^ 2)⁻¹ ≠ 0 :=
    Filter.Eventually.of_forall fun y => inv_enorm_sq_ne_zero (σ y)
  have hfalse : ∀ᵐ y : ℝ ∂volume, False := by
    filter_upwards [hae, hne] with y hy hy'
    exact hy' hy
  have hnull : (volume : Measure ℝ) Set.univ = 0 := by
    simpa using (ae_iff.1 hfalse)
  rw [Real.volume_univ] at hnull
  exact ENNReal.top_ne_zero hnull

/-- For a path with a continuous occupation density, the reciprocal square clock is the time
integral of the reciprocal square of the coefficient along the path. -/
private lemma levelClock_eq_setLIntegral_inv_enorm {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w) (s : ℝ≥0) :
    levelClock (reciprocalSquareMeasure σ) occDensity s w =
      ∫⁻ u in Set.Ioc 0 s, (‖σ (w.1 u)‖ₑ ^ 2)⁻¹ ∂lebesgueNNReal := by
  let d : ℝ → ℝ≥0∞ := fun y => (‖σ y‖ₑ ^ 2)⁻¹
  let g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (occDensity y s w)
  have hd : Measurable d := measurable_reciprocalDensity hs
  have hg : Measurable g :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_occDensity_spatial hw s).measurable
  have hocc : occ w s = volume.withDensity g := ((isOccGood_iff w).1 hw).2.2 s
  have hstep1 : levelClock (reciprocalSquareMeasure σ) occDensity s w =
      ∫⁻ y, d y * g y ∂volume := by
    rw [levelClock, reciprocalSquareMeasure]
    rw [lintegral_withDensity_eq_lintegral_mul volume hd hg]
    rfl
  have hstep2 : ∫⁻ y, d y * g y ∂volume = ∫⁻ y, d y ∂(volume.withDensity g) := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hg hd]
    exact lintegral_congr fun y => mul_comm (d y) (g y)
  have hstep3 : ∫⁻ y, d y ∂(volume.withDensity g) =
      ∫⁻ u in Set.Iic s, d (w.1 u) ∂lebesgueNNReal := by
    rw [← hocc, occ, lintegral_map hd w.2.measurable]
  have hstep4 : ∫⁻ u in Set.Iic s, d (w.1 u) ∂lebesgueNNReal =
      ∫⁻ u in Set.Ioc 0 s, d (w.1 u) ∂lebesgueNNReal := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    have hne0 : ∀ᵐ u ∂lebesgueNNReal, u ≠ 0 := by
      rw [ae_iff]
      simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
    refine lintegral_congr_ae (hne0.mono fun u hu => ?_)
    by_cases hle : u ≤ s
    · rw [Set.indicator_of_mem (show u ∈ Set.Iic s from hle),
        Set.indicator_of_mem
          (show u ∈ Set.Ioc 0 s from ⟨lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ u) (Ne.symm hu), hle⟩)]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Iic s from hle),
        Set.indicator_of_notMem (show u ∉ Set.Ioc 0 s from fun h => hle h.2)]
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- For a positive time, the reciprocal square clock is strictly positive. -/
private lemma levelClock_pos {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w) {s : ℝ≥0} (hspos : 0 < s) :
    0 < levelClock (reciprocalSquareMeasure σ) occDensity s w := by
  rw [levelClock_eq_setLIntegral_inv_enorm hs hw s, pos_iff_ne_zero]
  intro hzero
  have hf : Measurable fun u : ℝ≥0 => (‖σ (w.1 u)‖ₑ ^ 2)⁻¹ :=
    (measurable_reciprocalDensity hs).comp w.2.measurable
  have hae := (setLIntegral_eq_zero_iff' measurableSet_Ioc hf.aemeasurable).1 hzero
  have hnot : ∀ᵐ u ∂lebesgueNNReal, u ∉ Set.Ioc 0 s := by
    filter_upwards [hae, Filter.Eventually.of_forall
      (fun u => inv_enorm_sq_ne_zero (σ (w.1 u)))] with u hu hne hmem
    exact hne (hu hmem)
  have hnull : lebesgueNNReal (Set.Ioc 0 s) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 hnot
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] at hnull
  have hs0 : (s : ℝ≥0∞) = 0 := by simpa using hnull
  exact (ENNReal.coe_ne_zero.mpr hspos.ne') hs0

/-- The reciprocal square clock strictly increases from every finite reading. -/
private lemma levelClock_strictMono_of_lt_top {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w) {r s : ℝ≥0} (hrs : r < s)
    (hfin : levelClock (reciprocalSquareMeasure σ) occDensity r w < ∞) :
    levelClock (reciprocalSquareMeasure σ) occDensity r w <
      levelClock (reciprocalSquareMeasure σ) occDensity s w := by
  rw [levelClock_eq_setLIntegral_inv_enorm hs hw r,
    levelClock_eq_setLIntegral_inv_enorm hs hw s]
  let f : ℝ≥0 → ℝ≥0∞ := fun u => (‖σ (w.1 u)‖ₑ ^ 2)⁻¹
  have hf : Measurable f := (measurable_reciprocalDensity hs).comp w.2.measurable
  have hsplit : ∫⁻ u in Set.Ioc 0 s, f u ∂lebesgueNNReal =
      ∫⁻ u in Set.Ioc 0 r, f u ∂lebesgueNNReal +
        ∫⁻ u in Set.Ioc r s, f u ∂lebesgueNNReal := by
    rw [← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le (le_refl r))]
    rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ r) hrs.le]
  rw [hsplit]
  have hpos : 0 < ∫⁻ u in Set.Ioc r s, f u ∂lebesgueNNReal := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hae := (setLIntegral_eq_zero_iff' measurableSet_Ioc hf.aemeasurable).1 hzero
    have hnot : ∀ᵐ u ∂lebesgueNNReal, u ∉ Set.Ioc r s := by
      filter_upwards [hae, Filter.Eventually.of_forall
        (fun u => inv_enorm_sq_ne_zero (σ (w.1 u)))] with u hu hne hmem
      exact hne (hu hmem)
    have hnull : lebesgueNNReal (Set.Ioc r s) = 0 :=
      measure_eq_zero_iff_ae_notMem.2 hnot
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc] at hnull
    exact (ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hrs).ne') hnull
  have hfin' : ∫⁻ u in Set.Ioc 0 r, f u ∂lebesgueNNReal < ∞ := by
    change ∫⁻ u in Set.Ioc 0 r, (‖σ (w.1 u)‖ₑ ^ 2)⁻¹ ∂lebesgueNNReal < ∞
    rw [← levelClock_eq_setLIntegral_inv_enorm hs hw r]
    exact hfin
  exact ENNReal.lt_add_right hfin'.ne (ne_of_gt hpos)

/-- A finite value of `WithTop ℝ≥0` is the coercion of its `untopD 0`. -/
private lemma coe_untopD_eq_of_lt_top {a : WithTop ℝ≥0} (ha : a < ⊤) :
    ((a.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = a := by
  cases a with
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe s => rfl

/-- For a good path, if the inverse clock is finite at level `t` and reads `s`, then every `r < s`
has a reading strictly below `t`. -/
private lemma levelClock_lt_of_lt_inv_untopD {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w) {r t : ℝ≥0}
    (hfin : ClockInverse.inv (reciprocalSquareMeasure σ) t w < ⊤)
    (hr : r < (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0) :
    levelClock (reciprocalSquareMeasure σ) occDensity r w < (t : ℝ≥0∞) := by
  let s := (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0
  have hcut : ClockInverse.inv (reciprocalSquareMeasure σ) t w = (s : WithTop ℝ≥0) :=
    (coe_untopD_eq_of_lt_top hfin).symm
  have hle : levelClock (reciprocalSquareMeasure σ) occDensity r w ≤ (t : ℝ≥0∞) :=
    (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.1 r hr
  have hfinr : levelClock (reciprocalSquareMeasure σ) occDensity r w < ∞ :=
    lt_of_le_of_lt hle ENNReal.coe_lt_top
  have hrs' : r < s := hr
  obtain ⟨u, hru, hus⟩ := exists_between hrs'

  have hAu : levelClock (reciprocalSquareMeasure σ) occDensity u w ≤ (t : ℝ≥0∞) :=
    (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.1 u hus
  exact lt_of_lt_of_le (levelClock_strictMono_of_lt_top hs hw hru hfinr) hAu

/-- For a good path, if the inverse clock is finite at level `t` and reads `s`, then every `r > s`
has a reading strictly above `t`. -/
private lemma lt_levelClock_of_inv_untopD_lt {σ : ℝ → ℝ}
    {w : ContinuousPath ℝ} (hw : IsOccGood w) {r t : ℝ≥0}
    (hfin : ClockInverse.inv (reciprocalSquareMeasure σ) t w < ⊤)
    (hr : (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0 < r) :
    (t : ℝ≥0∞) < levelClock (reciprocalSquareMeasure σ) occDensity r w := by
  let s := (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0
  have hcut : ClockInverse.inv (reciprocalSquareMeasure σ) t w = (s : WithTop ℝ≥0) :=
    (coe_untopD_eq_of_lt_top hfin).symm
  exact (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.2 r hr

/-- At level zero, the inverse clock vanishes. -/
private lemma inv_zero_untopD {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hfin : ClockInverse.inv (reciprocalSquareMeasure σ) 0 w < ⊤) :
    (ClockInverse.inv (reciprocalSquareMeasure σ) 0 w).untopD 0 = 0 := by
  let s := (ClockInverse.inv (reciprocalSquareMeasure σ) 0 w).untopD 0
  have hcut : ClockInverse.inv (reciprocalSquareMeasure σ) 0 w = (s : WithTop ℝ≥0) :=
    (coe_untopD_eq_of_lt_top hfin).symm
  by_contra hs0
  have hspos : (0 : ℝ≥0) < s := pos_iff_ne_zero.mpr hs0
  obtain ⟨r, hr0, hrs⟩ := exists_between hspos
  have hAr : levelClock (reciprocalSquareMeasure σ) occDensity r w ≤ (0 : ℝ≥0∞) :=
    (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.1 r hrs
  have hApos : 0 < levelClock (reciprocalSquareMeasure σ) occDensity r w :=
    levelClock_pos hs hw hr0
  exact not_lt_of_ge hAr hApos

/-- At a finite reading `A r`, the inverse clock returns `r`. -/
private lemma inv_untopD_of_levelClock_lt_top {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w) {r : ℝ≥0}
    (hr : levelClock (reciprocalSquareMeasure σ) occDensity r w < ∞)
    (hfin : ClockInverse.inv (reciprocalSquareMeasure σ)
      (levelClock (reciprocalSquareMeasure σ) occDensity r w).toNNReal w < ⊤) :
    (ClockInverse.inv (reciprocalSquareMeasure σ)
      (levelClock (reciprocalSquareMeasure σ) occDensity r w).toNNReal w).untopD 0 = r := by
  let A : ℝ≥0 → ℝ≥0∞ := fun u => levelClock (reciprocalSquareMeasure σ) occDensity u w
  let s : ℝ≥0 := (A r).toNNReal
  let s' : ℝ≥0 := (ClockInverse.inv (reciprocalSquareMeasure σ) s w).untopD 0
  have hcut : ClockInverse.inv (reciprocalSquareMeasure σ) s w = (s' : WithTop ℝ≥0) :=
    (coe_untopD_eq_of_lt_top hfin).symm
  have hAs : A r = (s : ℝ≥0∞) := (ENNReal.coe_toNNReal hr.ne).symm
  have hle1 : r ≤ s' := by
    by_contra hlt
    have hsr : s' < r := lt_of_not_ge hlt
    obtain ⟨u, hsu, hur⟩ := exists_between hsr
    have hAu_lt : (s : ℝ≥0∞) < A u :=
      (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.2 u hsu
    have hAr_lt : A r < A u := by rwa [← hAs] at hAu_lt
    exact (not_lt_of_ge (ClockGrowth.levelClock_mono (reciprocalSquareMeasure σ) hw hur.le)) hAr_lt
  have hle2 : s' ≤ r := by
    by_contra hlt
    have hrs : r < s' := lt_of_not_ge hlt
    have hAs'_le : A s' ≤ (s : ℝ≥0∞) :=
      (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).1
    have hAs'_le' : A s' ≤ A r := by rwa [← hAs] at hAs'_le
    have hA_lt : A r < A s' := levelClock_strictMono_of_lt_top hs hw hrs hr
    exact (not_lt_of_ge hAs'_le') hA_lt
  exact le_antisymm hle2 hle1

/-- If the inverse clock at level `t` reads `s` and the clock at `s` is strictly below `t`, then the
clock is infinite at every later time. -/
private lemma levelClock_eq_top_of_lt {σ : ℝ → ℝ}
    {w : ContinuousPath ℝ} (hw : IsOccGood w) {s t : ℝ≥0}
    (hcut : ClockInverse.inv (reciprocalSquareMeasure σ) t w = (s : WithTop ℝ≥0))
    (hlt : levelClock (reciprocalSquareMeasure σ) occDensity s w < (t : ℝ≥0∞)) :
    ∀ r > s, levelClock (reciprocalSquareMeasure σ) occDensity r w = ∞ := by
  let A : ℝ≥0 → ℝ≥0∞ := fun u => levelClock (reciprocalSquareMeasure σ) occDensity u w
  intro r hr
  by_contra hne
  have hfinr : A r < ∞ := lt_top_iff_ne_top.2 hne
  have hcont : ContinuousOn A (Set.Iic r) :=
    (ClockGrowth.regular (reciprocalSquareMeasure σ) hw).2.2.2 r hfinr
  have htr : (t : ℝ≥0∞) < A r :=
    (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.2 r hr
  have hmem : (t : ℝ≥0∞) ∈ Set.uIcc (A s) (A r) := by
    rw [Set.uIcc_of_le (hlt.le.trans htr.le)]
    exact ⟨hlt.le, htr.le⟩
  have hcont' : ContinuousOn A (Set.uIcc s r) := by
    refine hcont.mono ?_
    rw [Set.uIcc_of_le hr.le]
    exact Set.Icc_subset_Iic_self
  obtain ⟨u, hu, hAu⟩ := intermediate_value_uIcc hcont' hmem
  rw [Set.uIcc_of_le hr.le] at hu
  have hsu_lt : s < u := by
    refine lt_of_le_of_ne hu.1 (fun h => ?_)
    rw [← h] at hAu
    exact (ne_of_lt hlt) hAu
  have htu : (t : ℝ≥0∞) < A u :=
    (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.2 u hsu_lt
  rw [hAu] at htu
  exact lt_irrefl _ htu

/-- If the inverse clock at level `t` reads `s` and the clock at `s` is strictly below `t`, then
every level above the clock reading at `s` has inverse equal to `s`. -/
private lemma inv_untopD_eq_of_lt_levelClock {σ : ℝ → ℝ}
    {w : ContinuousPath ℝ} (hw : IsOccGood w) {s t : ℝ≥0}
    (hcut : ClockInverse.inv (reciprocalSquareMeasure σ) t w = (s : WithTop ℝ≥0))
    (hlt : levelClock (reciprocalSquareMeasure σ) occDensity s w < (t : ℝ≥0∞)) :
    ∀ u : ℝ≥0, (levelClock (reciprocalSquareMeasure σ) occDensity s w).toNNReal ≤ u →
      (ClockInverse.inv (reciprocalSquareMeasure σ) u w).untopD 0 = s := by
  let A : ℝ≥0 → ℝ≥0∞ := fun r => levelClock (reciprocalSquareMeasure σ) occDensity r w
  intro u hu
  have hAs_fin : A s < ∞ := lt_trans hlt ENNReal.coe_lt_top
  have hcoeff : A s = ((A s).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hAs_fin.ne).symm
  have htop : ∀ r > s, A r = ∞ := levelClock_eq_top_of_lt hw hcut hlt
  have hinv_eq : ClockInverse.inv (reciprocalSquareMeasure σ) u w =
      sInf ((fun p : ℝ≥0 => (p : WithTop ℝ≥0)) '' {p : ℝ≥0 | (u : ℝ≥0∞) < A p}) := by
    simpa [inverseRate, debut, A] using ClockInverse.eq (reciprocalSquareMeasure σ) hw u
  have hset : {p : ℝ≥0 | (u : ℝ≥0∞) < A p} = Set.Ioi s := by
    ext p
    constructor
    · intro hp
      by_contra hle
      have hps : p ≤ s := le_of_not_gt hle
      have hAp_le : A p ≤ A s :=
        ClockGrowth.levelClock_mono (reciprocalSquareMeasure σ) hw hps
      have hAs_le : A s ≤ (u : ℝ≥0∞) := by
        rw [hcoeff]
        exact ENNReal.coe_le_coe.2 hu
      exact not_lt_of_ge (hAp_le.trans hAs_le) hp
    · intro hps
      change (u : ℝ≥0∞) < A p
      rw [htop p hps]
      exact ENNReal.coe_lt_top
  have hinv : ClockInverse.inv (reciprocalSquareMeasure σ) u w = (s : WithTop ℝ≥0) := by
    rw [hinv_eq, hset]
    have hne : (Set.Ioi s : Set ℝ≥0).Nonempty := ⟨s + 1, lt_add_one s⟩
    have hbdd : BddBelow (Set.Ioi s : Set ℝ≥0) := ⟨s, fun _ h => h.le⟩
    rw [← WithTop.coe_sInf' hne hbdd, csInf_Ioi]
  rw [hinv]
  rfl

/-- The inverse clock, read through `untopD 0`, is nondecreasing when it is finite at every level.
-/
private lemma monotone_inv_untopD {ν : Measure ℝ} {w : ContinuousPath ℝ}
    (hfin : ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤) :
    Monotone fun t : ℝ≥0 => (ClockInverse.inv ν t w).untopD 0 := by
  intro s t hst
  rw [← WithTop.coe_le_coe, coe_untopD_eq_of_lt_top (hfin s),
    coe_untopD_eq_of_lt_top (hfin t)]
  exact ClockInverse.mono ν w hst

/-- When the reciprocal square clock is finite at every level, its inverse is continuous. -/
private lemma continuous_inv_untopD {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hfin : ∀ t : ℝ≥0, ClockInverse.inv (reciprocalSquareMeasure σ) t w < ⊤) :
    Continuous fun t : ℝ≥0 => (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0 := by
  let T : ℝ≥0 → ℝ≥0 := fun t => (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0
  have hTmono : Monotone T := monotone_inv_untopD hfin
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · rw [ContinuousWithinAt, tendsto_order]
    constructor
    · intro a ha
      have hAa_lt : levelClock (reciprocalSquareMeasure σ) occDensity a w < (t0 : ℝ≥0∞) :=
        levelClock_lt_of_lt_inv_untopD hs hw (hfin t0) ha
      have hAa_fin : levelClock (reciprocalSquareMeasure σ) occDensity a w < ∞ :=
        lt_trans hAa_lt ENNReal.coe_lt_top
      have hAaa_lt : (levelClock (reciprocalSquareMeasure σ) occDensity a w).toNNReal < t0 := by
        rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hAa_fin.ne]
        exact hAa_lt
      obtain ⟨t1, hAaa_t1, ht1_t0⟩ := exists_between hAaa_lt
      have hAa_t1 : levelClock (reciprocalSquareMeasure σ) occDensity a w < (t1 : ℝ≥0∞) := by
        rw [← ENNReal.coe_toNNReal hAa_fin.ne]
        exact ENNReal.coe_lt_coe.2 hAaa_t1
      have hmem : Set.Ioo t1 t0 ∈ 𝓝[<] t0 := by
        have h1 : Set.Ioi t1 ∈ 𝓝 t0 := Ioi_mem_nhds ht1_t0
        exact inter_mem (nhdsWithin_le_nhds h1) self_mem_nhdsWithin
      filter_upwards [hmem] with t ht
      by_contra hnot
      have hTa : T t ≤ a := le_of_not_gt hnot
      have hAa_t : levelClock (reciprocalSquareMeasure σ) occDensity a w < (t : ℝ≥0∞) :=
        lt_trans hAa_t1 (ENNReal.coe_lt_coe.2 ht.1)
      rcases lt_or_eq_of_le hTa with hlt | heq
      · have hAt : (t : ℝ≥0∞) < levelClock (reciprocalSquareMeasure σ) occDensity a w :=
          lt_levelClock_of_inv_untopD_lt hw (hfin t) hlt
        exact (not_lt_of_ge hAt.le) hAa_t
      · have hcut : ClockInverse.inv (reciprocalSquareMeasure σ) t w = (a : WithTop ℝ≥0) := by
          calc
            ClockInverse.inv (reciprocalSquareMeasure σ) t w
                = ((T t : ℝ≥0) : WithTop ℝ≥0) := (coe_untopD_eq_of_lt_top (hfin t)).symm
            _ = (a : WithTop ℝ≥0) := by rw [heq]
        have hconst := inv_untopD_eq_of_lt_levelClock hw hcut hAa_t
        have hTt0 : T t0 = a := hconst t0 hAaa_lt.le
        exact (not_lt_of_ge hTt0.le) ha
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_of_le_of_lt (hTmono ht.le) hb
  · rw [ContinuousWithinAt, tendsto_order]
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact lt_of_lt_of_le ha (hTmono ht.le)
    · intro b hb
      have htb : (t0 : ℝ≥0∞) < levelClock (reciprocalSquareMeasure σ) occDensity b w :=
        lt_levelClock_of_inv_untopD_lt hw (hfin t0) hb
      obtain ⟨t1, ht0_t1, ht1_Ab⟩ : ∃ t1 : ℝ≥0, t0 < t1 ∧
          (t1 : ℝ≥0∞) < levelClock (reciprocalSquareMeasure σ) occDensity b w := by
        by_cases htop : levelClock (reciprocalSquareMeasure σ) occDensity b w = ⊤
        · exact ⟨t0 + 1, lt_add_one t0, by rw [htop]; exact ENNReal.coe_lt_top⟩
        · obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htb
          exact ⟨r, ENNReal.coe_lt_coe.1 h1, h2⟩
      have hmem : Set.Ioo t0 t1 ∈ 𝓝[>] t0 := by
        have h1 : Set.Iio t1 ∈ 𝓝 t0 := Iio_mem_nhds ht0_t1
        exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds h1)
      filter_upwards [hmem] with t ht
      have hlt_Ab : (t : ℝ≥0∞) < levelClock (reciprocalSquareMeasure σ) occDensity b w :=
        lt_trans (ENNReal.coe_lt_coe.2 ht.2) ht1_Ab
      by_contra hnot
      have hb_le : b ≤ T t := le_of_not_gt hnot
      have hcut : ClockInverse.inv (reciprocalSquareMeasure σ) t w = (T t : WithTop ℝ≥0) :=
        (coe_untopD_eq_of_lt_top (hfin t)).symm
      rcases lt_or_eq_of_le hb_le with hb_lt | hb_eq
      · have hle := (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).2.1 b hb_lt
        exact (not_lt_of_ge hle) hlt_Ab
      · have hle := (ClockGrowth.cut (reciprocalSquareMeasure σ) hw hcut).1
        rw [← hb_eq] at hle
        exact (not_lt_of_ge hle) hlt_Ab

/-- The squared extended norm times its inverse is `1` at a nonzero real number. -/
private lemma enorm_sq_mul_inv_enorm_sq {x : ℝ} (hx : x ≠ 0) :
    ‖x‖ₑ ^ 2 * (‖x‖ₑ ^ 2)⁻¹ = 1 := by
  have h0 : ‖x‖ₑ ^ 2 ≠ 0 := by
    intro h
    exact enorm_ne_zero.mpr hx ((pow_eq_zero_iff two_ne_zero).1 h)
  have htop : ‖x‖ₑ ^ 2 ≠ ∞ := ENNReal.pow_ne_top enorm_ne_top
  exact ENNReal.mul_inv_cancel h0 htop

/-- Under a Brownian path whose finite-clock readings avoid the singular set as required,
integrating the squared coefficient along the inverse reciprocal clock up to a level `t` yields the
inverse reading at `t`. -/
private lemma setLIntegral_coeff_eq_untopD {σ : ℝ → ℝ} (hs : Measurable σ)
    {w : ContinuousPath ℝ} (hw : IsOccGood w)
    (hz : (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0})
    (hfin : ∀ t : ℝ≥0, ClockInverse.inv (reciprocalSquareMeasure σ) t w < ⊤)
    (hafter : ∀ s t : ℝ≥0, s < t → w.1 s ∈ (reciprocalSquareMeasure σ).singularitySet →
      levelClock (reciprocalSquareMeasure σ) occDensity t w = ∞)
    (hTcont : Continuous fun t : ℝ≥0 =>
      (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0)
    (hTinv : ∀ r : ℝ≥0, levelClock (reciprocalSquareMeasure σ) occDensity r w < ∞ →
      (ClockInverse.inv (reciprocalSquareMeasure σ)
        (levelClock (reciprocalSquareMeasure σ) occDensity r w).toNNReal w).untopD 0 = r)
    (t : ℝ≥0) :
    (∫⁻ s in Set.Ioc 0 t,
        ‖σ (w.1 ((ClockInverse.inv (reciprocalSquareMeasure σ) s w).untopD 0))‖ₑ ^ 2
          ∂lebesgueNNReal) =
      (((ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0 : ℝ≥0) : ℝ≥0∞) := by
  let ν := reciprocalSquareMeasure σ
  let A : ℝ≥0 → ℝ≥0∞ := fun r => levelClock ν occDensity r w
  let T : ℝ≥0 → ℝ≥0 := fun u => (ClockInverse.inv ν u w).untopD 0
  let coeff : ℝ≥0 → ℝ≥0∞ := fun u => ‖σ (w.1 (T u))‖ₑ ^ 2
  let v_rate : ℝ≥0 → ℝ≥0∞ := fun r => (‖σ (w.1 r)‖ₑ ^ 2)⁻¹
  let s0 : ℝ≥0 := T t
  let a0 : ℝ≥0 := (A s0).toNNReal
  change (∫⁻ s in Set.Ioc 0 t, coeff s ∂lebesgueNNReal) = (s0 : ℝ≥0∞)
  have hcut_t : ClockInverse.inv ν t w = (s0 : WithTop ℝ≥0) :=
    (coe_untopD_eq_of_lt_top (hfin t)).symm
  have hAs0_le_t : A s0 ≤ (t : ℝ≥0∞) :=
    (ClockGrowth.cut ν hw hcut_t).1
  have hAs0_lt_top : A s0 < ∞ := lt_of_le_of_lt hAs0_le_t ENNReal.coe_lt_top
  have hAs0_coe : A s0 = (a0 : ℝ≥0∞) := (ENNReal.coe_toNNReal hAs0_lt_top.ne).symm
  have ha0_le_t : a0 ≤ t := by
    rw [← ENNReal.coe_le_coe, ← hAs0_coe]
    exact hAs0_le_t
  have hv_rate_meas : Measurable v_rate := (measurable_reciprocalDensity hs).comp w.2.measurable
  have hcoeff_meas : Measurable coeff := by
    have hTcont' : Continuous T := hTcont
    have hcomp : Measurable fun u : ℝ≥0 => σ (w.1 (T u)) :=
      hs.comp (w.2.measurable.comp hTcont'.measurable)
    exact hcomp.enorm.pow_const 2
  have hM_eq : (∫⁻ r in Set.Ioc 0 s0, v_rate r ∂lebesgueNNReal) = A s0 :=
    (levelClock_eq_setLIntegral_inv_enorm hs hw s0).symm
  have hM_fin : (∫⁻ r in Set.Ioc 0 s0, v_rate r ∂lebesgueNNReal) < ∞ := by
    rw [hM_eq]
    exact hAs0_lt_top
  let c : ℝ≥0 → ℝ≥0 := fun r => (∫⁻ q in Set.Ioc 0 r, v_rate q ∂lebesgueNNReal).toNNReal
  have hc_eq_A : ∀ r : ℝ≥0, c r = (A r).toNNReal := by
    intro r
    dsimp only [c, A]
    rw [← levelClock_eq_setLIntegral_inv_enorm hs hw r]
  have hsub := RateSubstitution.sub v_rate hv_rate_meas s0 hM_fin coeff hcoeff_meas
  have hsub' : (∫⁻ s in Set.Ioc 0 s0, coeff (c s) * v_rate s ∂lebesgueNNReal) =
      ∫⁻ u in Set.Ioc 0 (c s0), coeff u ∂lebesgueNNReal := by
    simpa [c] using hsub
  have hv_ae_lt_top : ∀ᵐ u ∂(lebesgueNNReal.restrict (Set.Ioc 0 s0)), v_rate u < ∞ :=
    ae_lt_top hv_rate_meas (by rw [hM_eq]; exact hAs0_lt_top.ne)
  have hσ_ne : ∀ᵐ u ∂(lebesgueNNReal.restrict (Set.Ioc 0 s0)), σ (w.1 u) ≠ 0 := by
    filter_upwards [hv_ae_lt_top] with u hu h0
    have htop : v_rate u = ∞ := by
      simp [v_rate, h0]
    exact (ne_of_lt hu) htop
  have hinl_eq : (∫⁻ s in Set.Ioc 0 s0, coeff (c s) * v_rate s ∂lebesgueNNReal) =
      ∫⁻ s in Set.Ioc 0 s0, Set.indicator {u : ℝ≥0 | σ (w.1 u) ≠ 0} 1 s
        ∂lebesgueNNReal := by
    refine setLIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs_mem
    have hs_le : s ≤ s0 := hs_mem.2
    have hAs_fin : A s < ∞ :=
      lt_of_le_of_lt (ClockGrowth.levelClock_mono ν hw hs_le) hAs0_lt_top
    have hTcs : T (c s) = s := by
      rw [hc_eq_A s]
      exact hTinv s hAs_fin
    have hcoeff_eq : coeff (c s) = ‖σ (w.1 s)‖ₑ ^ 2 := by
      simp only [coeff, hTcs]
    change coeff (c s) * v_rate s = Set.indicator {u : ℝ≥0 | σ (w.1 u) ≠ 0} 1 s
    rw [hcoeff_eq]
    by_cases h0 : σ (w.1 s) = 0
    · simp [v_rate, h0]
    · simp [v_rate, h0, enorm_sq_mul_inv_enorm_sq h0]
  have hind_int : (∫⁻ s in Set.Ioc 0 s0,
      Set.indicator {u : ℝ≥0 | σ (w.1 u) ≠ 0} 1 s ∂lebesgueNNReal) = (s0 : ℝ≥0∞) := by
    calc
      (∫⁻ s in Set.Ioc 0 s0, Set.indicator {u : ℝ≥0 | σ (w.1 u) ≠ 0} 1 s ∂lebesgueNNReal)
          = ∫⁻ s in Set.Ioc 0 s0, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
            refine lintegral_congr_ae ?_
            filter_upwards [hσ_ne] with s hs_mem
            exact Set.indicator_of_mem hs_mem 1
      _ = lebesgueNNReal (Set.Ioc 0 s0) := by rw [setLIntegral_const, one_mul]
      _ = (s0 : ℝ≥0∞) := by
            rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
            simp
  have hc_s0 : c s0 = a0 := hc_eq_A s0
  have hsub_eq : (∫⁻ u in Set.Ioc 0 a0, coeff u ∂lebesgueNNReal) = (s0 : ℝ≥0∞) := by
    rw [hc_s0] at hsub'
    rw [← hsub', hinl_eq, hind_int]
  have hsplit : (∫⁻ u in Set.Ioc 0 t, coeff u ∂lebesgueNNReal) =
      ∫⁻ u in Set.Ioc 0 a0, coeff u ∂lebesgueNNReal +
        ∫⁻ u in Set.Ioc a0 t, coeff u ∂lebesgueNNReal := by
    rw [← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le (le_refl a0))]
    rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ a0) ha0_le_t]
  have htail : (∫⁻ u in Set.Ioc a0 t, coeff u ∂lebesgueNNReal) = 0 := by
    by_cases h_eq : a0 = t
    · rw [← h_eq]
      simp
    · have ha0_lt_t : a0 < t := lt_of_le_of_ne ha0_le_t h_eq
      have hlt_As0_t : A s0 < (t : ℝ≥0∞) := by
        rw [hAs0_coe]
        exact ENNReal.coe_lt_coe.2 ha0_lt_t
      have htop : ∀ r > s0, A r = ∞ := levelClock_eq_top_of_lt hw hcut_t hlt_As0_t
      have hconst : ∀ u : ℝ≥0, a0 ≤ u → T u = s0 := by
        intro u hu
        exact inv_untopD_eq_of_lt_levelClock hw hcut_t hlt_As0_t u hu
      have hmem_s0 : w.1 s0 ∈ ν.singularitySet := by
        by_contra hnot
        simp only [Measure.singularitySet, Set.mem_ofPred_eq, not_forall] at hnot
        obtain ⟨U, hU_nhds, hU_ne_top⟩ := hnot
        let V : Set ℝ := interior U
        have hV_open : IsOpen V := isOpen_interior
        have hV_mem : w.1 s0 ∈ V := mem_interior_iff_mem_nhds.2 hU_nhds
        have hV_fin : ν V ≠ ∞ :=
          ne_top_of_le_ne_top hU_ne_top (by simpa [V] using measure_mono (interior_subset : interior U ⊆ U))
        obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.1 (hV_open.mem_nhds hV_mem)
        obtain ⟨δ, hδpos, hδ⟩ :=
          Metric.continuousAt_iff.1 (w.2.continuousAt (x := s0)) ε hεpos
        let δ' : ℝ≥0 := ⟨δ / 2, by linarith⟩
        have hδ'pos : (0 : ℝ≥0) < δ' := by
          rw [← NNReal.coe_lt_coe]
          change (0 : ℝ) < δ / 2
          linarith
        have hright : ∀ t : ℝ≥0, s0 ≤ t → t ≤ s0 + δ' → w.1 t ∈ V := by
          intro t ht0 ht1
          have hdist : dist t s0 < δ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht0))]
            have ht1' : (t : ℝ) ≤ (s0 : ℝ) + (δ' : ℝ) := by exact_mod_cast ht1
            have hδ' : (δ' : ℝ) = δ / 2 := rfl
            linarith
          exact hball (Metric.mem_ball.2 (hδ hdist))
        have hav : ∀ t : ℝ≥0, t ≤ s0 + δ' → w.1 t ∉ ν.singularitySet := by
          intro t ht
          by_cases hts : t < s0
          · intro hmem
            exact (ne_of_lt hAs0_lt_top) (hafter t s0 hts hmem)
          · have ht0 : s0 ≤ t := le_of_not_gt hts
            have htV : w.1 t ∈ V := hright t ht0 ht
            intro hmem
            exact hV_fin (hmem V (hV_open.mem_nhds htV))
        have hfin_end : A (s0 + δ') < ∞ :=
          SingularDebut.before ν hw hav
        have htop_end : A (s0 + δ') = ∞ :=
          htop (s0 + δ') (lt_add_of_pos_right s0 hδ'pos)
        exact (ne_of_lt hfin_end) htop_end
      have hσ0 : σ (w.1 s0) = 0 := hz hmem_s0
      refine (setLIntegral_eq_zero_iff' measurableSet_Ioc hcoeff_meas.aemeasurable).2 ?_
      filter_upwards with u hu
      have hTu : T u = s0 := hconst u hu.1.le
      simp [coeff, hTu, hσ0]
  rw [hsplit, hsub_eq, htail, add_zero]

/-- Inverse substitution up to a singular level: on a Brownian path with continuous occupation
density, the inverse of the reciprocal-square clock is continuous, vanishes at zero, inverts every
finite clock reading, and the integral of the squared coefficient along the inverse clock up to a
level `t` equals the inverse reading at `t`. -/
theorem change {σ : ℝ → ℝ} {W : Kernel ℝ (ContinuousPath ℝ)}
    (hs : Measurable σ)
    (hz : (reciprocalSquareMeasure σ).singularitySet ⊆ {x | σ x = 0})
    (hW : IsRealBrownianFamily W) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ w ∂μ.bind W,
      let A := levelClock (reciprocalSquareMeasure σ) occDensity
      let T := fun t ↦ (ClockInverse.inv (reciprocalSquareMeasure σ) t w).untopD 0
      T 0 = 0 ∧ Continuous T ∧ Monotone T ∧
        (∀ r, A r w < ∞ → T (A r w).toNNReal = r) ∧
        ∀ t, (∫⁻ s in Set.Ioc 0 t, ‖σ (w.1 (T s))‖ₑ ^ 2 ∂lebesgueNNReal) = T t := by
  let ν := reciprocalSquareMeasure σ
  have hν_ne : ν ≠ 0 := reciprocalSquareMeasure_ne_zero hs
  have hnat : ∀ᵐ w ∂μ.bind W, ∀ n : ℕ, ClockInverse.inv ν (n : ℝ≥0) w < ⊤ := by
    rw [ae_all_iff]
    intro n
    have hS : MeasurableSet {w : ContinuousPath ℝ | ClockInverse.inv ν (n : ℝ≥0) w = ⊤} :=
      (ClockInverse.stop ν (n : ℝ≥0)).measurableSet_eq_top
    have hzero : (μ.bind W) {w : ContinuousPath ℝ | ClockInverse.inv ν (n : ℝ≥0) w = ⊤} = 0 := by
      rw [Measure.bind_apply hS W.measurable.aemeasurable]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      have hfin_x : ∀ᵐ w ∂W x, ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤ :=
        ClockGrowth.finite hW hν_ne x
      have hae : ∀ᵐ w ∂W x,
          w ∉ {w : ContinuousPath ℝ | ClockInverse.inv ν (n : ℝ≥0) w = ⊤} := by
        filter_upwards [hfin_x] with w hw
        exact ne_of_lt (hw (n : ℝ≥0))
      exact measure_eq_zero_iff_ae_notMem.2 hae
    rw [ae_iff]
    simpa using hzero
  have hinf : ∀ᵐ w ∂μ.bind W, ∀ t : ℝ≥0, ClockInverse.inv ν t w < ⊤ := by
    filter_upwards [hnat] with w hw
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
    have htn : t ≤ (n : ℝ≥0) := NNReal.coe_le_coe.1 (by simpa using hn)
    exact lt_of_le_of_lt (ClockInverse.mono ν w htn) (hw n)
  have hafter_ae : ∀ᵐ w ∂μ.bind W, ∀ s t : ℝ≥0, s < t →
      w.1 s ∈ ν.singularitySet → levelClock ν occDensity t w = ∞ :=
    SingularDebut.mixture hW ν μ
  filter_upwards [BrownianLift.good hW μ, hinf, hafter_ae] with w hgood hfin hafter
  let A : ℝ≥0 → ℝ≥0∞ := fun r => levelClock ν occDensity r w
  let T : ℝ≥0 → ℝ≥0 := fun u => (ClockInverse.inv ν u w).untopD 0
  dsimp only
  change T 0 = 0 ∧ Continuous T ∧ Monotone T ∧
    (∀ r, A r < ∞ → T (A r).toNNReal = r) ∧
    ∀ t, (∫⁻ s in Set.Ioc 0 t, ‖σ (w.1 (T s))‖ₑ ^ 2 ∂lebesgueNNReal) = (T t : ℝ≥0∞)
  have hT0 : T 0 = 0 := inv_zero_untopD hs hgood (hfin 0)
  have hTcont : Continuous T := continuous_inv_untopD hs hgood hfin
  have hTmono : Monotone T := monotone_inv_untopD hfin
  have hTinv : ∀ r : ℝ≥0, A r < ∞ → T (A r).toNNReal = r := by
    intro r hr
    exact inv_untopD_of_levelClock_lt_top hs hgood hr (hfin (A r).toNNReal)
  have hint : ∀ t : ℝ≥0,
      (∫⁻ s in Set.Ioc 0 t, ‖σ (w.1 (T s))‖ₑ ^ 2 ∂lebesgueNNReal) = (T t : ℝ≥0∞) := by
    intro t
    exact setLIntegral_coeff_eq_untopD hs hgood hz hfin hafter hTcont hTinv t
  exact ⟨hT0, hTcont, hTmono, hTinv, hint⟩

end ReciprocalClock

end Kallenberg.Internal.OneDimensionalDiffusions
