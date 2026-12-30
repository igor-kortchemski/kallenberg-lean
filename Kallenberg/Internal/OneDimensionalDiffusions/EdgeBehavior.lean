/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.OneDimensionalDiffusions.ExitPotential
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.UniformTrials
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
-- `import all` for the private `measurable_shift_time`
import all Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.SingularDebut
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.TraceExit
import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
-- `import all` for the private `denseRange_nnratCast`
import all Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
import Kallenberg.Internal.OneDimensionalDiffusions.ClockInverse
import Kallenberg.Internal.OneDimensionalDiffusions.ClockGrowth
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
-- `import all` for the private `timeToENNReal_lt_top_iff`
import all Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Auxiliary results: Singular, absorbing and accessible ends

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.BoundaryTests`: a
finite endpoint of a time-changed Brownian motion is absorbing exactly when it is singular for the
speed measure, and it is accessible exactly when the speed measure has a finite first moment
relative to it on some neighbourhood. -/

@[expose] public section

set_option linter.style.longFile 2300

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open Kallenberg.Internal.LocalTime

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ} {e : ℝ}

/-- The endpoints in the extended line of an interval `I` and the side of a finite endpoint `e` of
`closure I`. -/
private lemma exists_endpoints (hI : I.OrdConnected) (hne : (interior I).Nonempty) {e : ℝ}
    (he : e ∈ closure I \ interior I) :
    ∃ a b : EReal, a < b ∧ closure ((↑) '' I : Set EReal) = Set.Icc a b ∧
      ((↑) '' interior I : Set EReal) = Set.Ioo a b ∧
      closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b} ∧ ((e : EReal) = a ∨ (e : EReal) = b) := by
  obtain ⟨a, b, hab, hcl, himg, hclR, -⟩ := IntervalEnds.ends hI hne
  refine ⟨a, b, hab, hcl, himg, hclR, ?_⟩
  have hmem : (e : EReal) ∈ Set.Icc a b := by
    have h := he.1
    rw [hclR] at h
    exact h
  have hnot : (e : EReal) ∉ Set.Ioo a b := by
    intro h
    apply he.2
    rw [← himg] at h
    obtain ⟨x, hx, hxe⟩ := h
    exact EReal.coe_injective hxe ▸ hx
  rcases hmem with ⟨hae, heb⟩
  by_cases ha : (e : EReal) = a
  · exact Or.inl ha
  · by_cases hb : (e : EReal) = b
    · exact Or.inr hb
    · exact absurd ⟨lt_of_le_of_ne hae (Ne.symm ha), lt_of_le_of_ne heb hb⟩ hnot

/-- If `e` is the right endpoint of `closure I`, then `closure I ⊆ (-∞, e]`. -/
private lemma closure_subset_Iic_of_right_endpoint {a b : EReal}
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b}) (hb : (e : EReal) = b) :
    closure I ⊆ Set.Iic e := by
  intro x hx
  rw [hclR] at hx
  have hxb : (x : EReal) ≤ (e : EReal) := by
    have h' := hx.2
    rwa [← hb] at h'
  exact EReal.coe_le_coe_iff.1 hxb

/-- If `e` is the left endpoint of `closure I`, then `closure I ⊆ [e, ∞)`. -/
private lemma closure_subset_Ici_of_left_endpoint {a b : EReal}
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b}) (ha : (e : EReal) = a) :
    closure I ⊆ Set.Ici e := by
  intro x hx
  rw [hclR] at hx
  have hex : (e : EReal) ≤ (x : EReal) := by
    have h' := hx.1
    rwa [← ha] at h'
  exact EReal.coe_le_coe_iff.1 hex

/-- If `e` is the right endpoint of `closure I`, then `interior I ⊆ (-∞, e)`. -/
private lemma interior_subset_Iio_of_right_endpoint {a b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) (hb : (e : EReal) = b) :
    interior I ⊆ Set.Iio e := by
  intro x hx
  have hx' : (x : EReal) ∈ Set.Ioo a b := by
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  have hxb : (x : EReal) < (e : EReal) := by
    have h' := hx'.2
    rwa [← hb] at h'
  exact EReal.coe_lt_coe_iff.1 hxb

/-- If `e` is the left endpoint of `closure I`, then `interior I ⊆ (e, ∞)`. -/
private lemma interior_subset_Ioi_of_left_endpoint {a b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) (ha : (e : EReal) = a) :
    interior I ⊆ Set.Ioi e := by
  intro x hx
  have hx' : (x : EReal) ∈ Set.Ioo a b := by
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  have hex : (e : EReal) < (x : EReal) := by
    have h' := hx'.1
    rwa [← ha] at h'
  exact EReal.coe_lt_coe_iff.1 hex

/-- Near the right endpoint `e` of `closure I` there are interior points of `I`. -/
private lemma exists_interior_lt_of_right_endpoint {a b : EReal}
    (hab : a < b) (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) (hb : (e : EReal) = b)
    {δ : ℝ} (hδ : 0 < δ) : ∃ d ∈ interior I, e - δ < d ∧ d < e := by
  have hae : a < (e : EReal) := by rw [hb]; exact hab
  obtain ⟨m, ham, hme⟩ : ∃ m : ℝ, a < (m : EReal) ∧ m < e := by
    by_cases ha : a = ⊥
    · refine ⟨e - 1, ?_, by linarith⟩
      rw [ha]
      exact bot_lt_iff_ne_bot.2 (EReal.coe_ne_bot _)
    · have hat : a ≠ ⊤ := ne_top_of_lt hae
      have har : (a.toReal : EReal) = a := EReal.coe_toReal hat ha
      have ha' : a.toReal < e := by
        have h' := hae
        rw [← har] at h'
        exact EReal.coe_lt_coe_iff.1 h'
      refine ⟨(a.toReal + e) / 2, ?_, by linarith⟩
      calc a = (a.toReal : EReal) := har.symm
        _ < ((a.toReal + e) / 2 : ℝ) := EReal.coe_lt_coe_iff.2 (by linarith)
  let d : ℝ := (max m (e - δ) + e) / 2
  have hmax : max m (e - δ) < e := max_lt hme (by linarith)
  have hmd' : m < d := by dsimp only [d]; linarith [le_max_left m (e - δ)]
  have hed : e - δ < d := by dsimp only [d]; linarith [le_max_right m (e - δ)]
  have hde : d < e := by dsimp only [d]; linarith
  have ha_d : a < (d : EReal) := ham.trans (EReal.coe_lt_coe_iff.2 hmd')
  have hd_b : (d : EReal) < b := by
    rw [← hb]
    exact EReal.coe_lt_coe_iff.2 hde
  have hd' : (d : EReal) ∈ ((↑) '' interior I : Set EReal) := by
    rw [himg]
    exact ⟨ha_d, hd_b⟩
  obtain ⟨z, hz, hzd⟩ := hd'
  have hzd' : z = d := EReal.coe_injective hzd
  refine ⟨d, ?_, hed, hde⟩
  rwa [hzd'] at hz

/-- Near the left endpoint `e` of `closure I` there are interior points of `I`. -/
private lemma exists_interior_gt_of_left_endpoint {a b : EReal}
    (hab : a < b) (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) (ha : (e : EReal) = a)
    {δ : ℝ} (hδ : 0 < δ) : ∃ d ∈ interior I, e < d ∧ d < e + δ := by
  have heb : (e : EReal) < b := by rw [ha]; exact hab
  obtain ⟨m, hem, hmb⟩ : ∃ m : ℝ, e < m ∧ (m : EReal) < b := by
    by_cases hb : b = ⊤
    · refine ⟨e + 1, by linarith, ?_⟩
      rw [hb]
      exact lt_top_iff_ne_top.2 (EReal.coe_ne_top _)
    · have hbne : b ≠ ⊥ := ne_bot_of_gt heb
      have hbr : (b.toReal : EReal) = b := EReal.coe_toReal hb hbne
      have hb' : e < b.toReal := by
        have h' := heb
        rw [← hbr] at h'
        exact EReal.coe_lt_coe_iff.1 h'
      refine ⟨(e + b.toReal) / 2, by linarith, ?_⟩
      calc ((e + b.toReal) / 2 : EReal) = ((e + b.toReal) / 2 : ℝ) := rfl
        _ < (b.toReal : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
        _ = b := hbr
  let d : ℝ := (e + min m (e + δ)) / 2
  have hmin : e < min m (e + δ) := lt_min hem (by linarith)
  have hed : e < d := by dsimp only [d]; linarith [min_le_right m (e + δ)]
  have hmd : d < m := by dsimp only [d]; linarith [min_le_left m (e + δ)]
  have hdδ : d < e + δ := by dsimp only [d]; linarith [min_le_right m (e + δ)]
  have ha_d : a < (d : EReal) := by
    calc a = (e : EReal) := ha.symm
      _ < (d : EReal) := EReal.coe_lt_coe_iff.2 hed
  have hd_b : (d : EReal) < b := (EReal.coe_lt_coe_iff.2 hmd).trans hmb
  have hd' : (d : EReal) ∈ ((↑) '' interior I : Set EReal) := by
    rw [himg]
    exact ⟨ha_d, hd_b⟩
  obtain ⟨z, hz, hzd⟩ := hd'
  have hzd' : z = d := EReal.coe_injective hzd
  refine ⟨d, ?_, hed, hdδ⟩
  rwa [hzd'] at hz

/-- The integral of `1` over the times strictly before `T` is `T`. -/
private lemma setLIntegral_one_lt_exit (T : WithTop ℝ≥0) :
    ∫⁻ _ in {t : ℝ≥0 | (t : WithTop ℝ≥0) < T}, (1 : ℝ≥0∞) ∂lebesgueNNReal = timeToENNReal T := by
  rw [← Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt T, setLIntegral_const, one_mul]

/-- The mean exit time under `P` is the integral of the exit time of the time-changed Brownian path.
-/
private lemma lintegral_exit_changed_eq {W : Kernel ℝ (ContinuousPath ℝ)} (hν : IsTimeChangeMeasure I P ν)
    (hbase : SpeedSupport.Base I ν) (hw : IsRealBrownianFamily W) {x : ℝ} (hx : x ∈ closure I)
    {a b : EReal} :
    ∫⁻ ω, timeToENNReal (firstHitTimePair a b ω.1) ∂P (x : EReal) =
      ∫⁻ w, timeToENNReal (firstHitTimePair a b (TraceContinuity.changed ν w).1) ∂W x := by
  let g : ContinuousPath EReal → ℝ≥0∞ := fun ω ↦ timeToENNReal (firstHitTimePair a b ω.1)
  have hg : Measurable g :=
    Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
      (fun t => (HitEvents.hit_pair a b).measurable' measurableSet_Ioi)
  have hlaw := NaturalClock.law hν hbase hw hx
  rw [hlaw]
  exact lintegral_map (f := g) (g := TraceContinuity.changed ν) (μ := W x) hg (TraceContinuity.meas ν)

/-- If the clock is infinite at every positive time, then the inverse clock is zero. -/
private lemma inv_eq_zero_of_levelClock_eq_top {w : ContinuousPath ℝ}
    (hw : LocalTime.IsOccGood w) (htop : ∀ q : ℝ≥0, 0 < q → levelClock ν Internal.LocalTime.occDensity q w = ∞)
    (t : ℝ≥0) : ClockInverse.inv ν t w = 0 := by
  rw [ClockInverse.eq ν hw t]
  set S : Set (WithTop ℝ≥0) := (fun q : ℝ≥0 ↦ (q : WithTop ℝ≥0)) ''
    {q : ℝ≥0 | (t : ℝ≥0∞) < levelClock ν Internal.LocalTime.occDensity q w} with hS
  change sInf S = 0
  have hmem_pos : ∀ q : ℝ≥0, 0 < q → ((q : WithTop ℝ≥0) ∈ S) := by
    intro q hq
    refine ⟨q, ?_, rfl⟩
    change (t : ℝ≥0∞) < levelClock ν Internal.LocalTime.occDensity q w
    rw [htop q hq]
    exact ENNReal.coe_lt_top
  refine le_antisymm ?_ (le_sInf fun y hy => by
    obtain ⟨q, -, rfl⟩ := hy
    exact zero_le)
  by_contra h
  have hpos : 0 < sInf S := lt_of_not_ge h
  have hmem1 : ((1 : ℝ≥0) : WithTop ℝ≥0) ∈ S := hmem_pos 1 one_pos
  have hne_top : sInf S ≠ ⊤ := by
    intro htop'
    have hle := sInf_le hmem1
    rw [htop'] at hle
    simp at hle
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne_top
  have hr0 : 0 < r := by
    rw [← hr] at hpos
    exact WithTop.coe_lt_coe.1 hpos
  have hle := sInf_le (hmem_pos (r / 2) (half_pos hr0))
  rw [← hr] at hle
  rw [WithTop.coe_le_coe] at hle
  exact not_le_of_gt (half_lt_self hr0) hle

/-- A singular finite endpoint is absorbing. -/
private lemma absorbing_of_singular (hp : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    (he : e ∈ closure I \ interior I) (he_sing : e ∈ ν.singularitySet) : IsAbsorbingPoint P (e : EReal) := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hlaw := NaturalClock.law hν hbase hw he.1
  have hW : ∀ᵐ w ∂W e, ∀ t : ℝ≥0, (TraceContinuity.changed ν w).1 t = (e : EReal) := by
    filter_upwards [Internal.LocalTime.ae_isOccGood hw e, SingularDebut.afterHit hw ν e,
      (isTranslationFamily_of_isRealBrownianFamily hw).ae_eval_zero e,
      ClockGrowth.finite hw (SpeedSupport.facts hbase).2.1 e] with w hgood hafter h0 hfin
    have htop : ∀ q : ℝ≥0, 0 < q → levelClock ν Internal.LocalTime.occDensity q w = ∞ := by
      intro q hq
      exact hafter 0 q hq (by rwa [h0])
    intro t
    rw [TraceContinuity.changed_apply hbase hgood hfin t,
      inv_eq_zero_of_levelClock_eq_top hgood htop t]
    change (w.1 0 : EReal) = (e : EReal)
    rw [h0]
  have hP : ∀ᵐ ω ∂P (e : EReal), ∀ t : ℝ≥0, ω.1 t = (e : EReal) := by
    rw [hlaw]
    have hrat : ∀ᵐ ω ∂(W e).map (TraceContinuity.changed ν), ∀ q : ℚ≥0, ω.1 (q : ℝ≥0) = (e : EReal) := by
      rw [ae_all_iff]
      intro q
      refine (ae_map_iff (TraceContinuity.meas ν).aemeasurable ?_).2 ?_
      · exact ((measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe) (measurableSet_singleton _)
      · filter_upwards [hW] with w hw
        exact hw (q : ℝ≥0)
    filter_upwards [hrat] with ω hω t
    have hdense : Dense (Set.range ((↑) : ℚ≥0 → ℝ≥0)) := TraceContinuity.denseRange_nnratCast
    exact congrFun (Continuous.ext_on hdense ω.2 continuous_const (fun s hs => by
      obtain ⟨q, -, rfl⟩ := hs
      exact hω q)) t
  exact hP

/-- A probability measure cannot concentrate both on an event and on its complement. -/
private lemma not_isAbsorbingPoint_of_ae_not (hprob : IsProbabilityMeasure (P (e : EReal)))
    (h : ∀ᵐ ω ∂P (e : EReal), ¬ ∀ t : ℝ≥0, ω.1 t = (e : EReal)) :
    ¬ IsAbsorbingPoint P (e : EReal) := by
  intro habs
  have hfalse : ∀ᵐ ω ∂P (e : EReal), False := (h.and habs).mono fun ω hω => hω.1 hω.2
  have hzero : (P (e : EReal)) Set.univ = 0 := by
    have h' := (ae_iff (μ := P (e : EReal)) (p := fun _ : ContinuousPath EReal => False)).1 hfalse
    have hset : {ω : ContinuousPath EReal | ¬ False} = Set.univ := by simp
    rwa [hset] at h'
  rw [measure_univ] at hzero
  exact one_ne_zero hzero

/-- On the right of a finite right endpoint `e`, the Green function of the interval `(d, ∞)` is
bounded by a constant outside a null exterior half-line. -/
private lemma lintegral_green_top_right_lt_top {a b : EReal}
    (hbase : SpeedSupport.Base I ν) (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (hb : (e : EReal) = b) {d : ℝ} (hfin : ν (Set.Icc d e) < ∞) :
    ∫⁻ y, intervalGreenFunction (d : EReal) ⊤ e y ∂ν < ∞ := by
  have hcl : closure I ⊆ Set.Iic e := closure_subset_Iic_of_right_endpoint hclR hb
  have hν_cl : ν (closure I)ᶜ = 0 := hbase.2.2.1
  have hν_Ioi : ν (Set.Ioi e) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hν_cl
    intro hmem
    exact not_le_of_gt hy (hcl hmem)
  have hg_eq : ∀ y : ℝ, intervalGreenFunction (d : EReal) ⊤ e y = ENNReal.ofReal (2 * (min e y - d)) := by
    intro y
    simp [intervalGreenFunction]
  have hae : ∀ᵐ y ∂ν, intervalGreenFunction (d : EReal) ⊤ e y ≤
      (Set.Icc d e).indicator (fun _ => ENNReal.ofReal (2 * (e - d))) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν_Ioi] with y hy
    by_cases hyd : y < d
    · have hg0 : intervalGreenFunction (d : EReal) ⊤ e y = 0 := by
        rw [hg_eq, min_eq_right (le_of_not_gt (by simpa using hy)), ENNReal.ofReal_eq_zero.2 (by linarith)]
      rw [hg0]
      exact zero_le
    · have hyge : d ≤ y := le_of_not_gt hyd
      have hye : y ≤ e := le_of_not_gt hy
      have hyIcc : y ∈ Set.Icc d e := ⟨hyge, hye⟩
      rw [Set.indicator_of_mem hyIcc, hg_eq y, min_eq_right hye]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ y, intervalGreenFunction (d : EReal) ⊤ e y ∂ν
      ≤ ∫⁻ y, (Set.Icc d e).indicator (fun _ => ENNReal.ofReal (2 * (e - d))) y ∂ν :=
        lintegral_mono_ae hae
    _ = ∫⁻ y in Set.Icc d e, ENNReal.ofReal (2 * (e - d)) ∂ν := by
        rw [lintegral_indicator measurableSet_Icc]
    _ = ENNReal.ofReal (2 * (e - d)) * ν (Set.Icc d e) := by
        rw [setLIntegral_const]
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- Under Brownian motion, the stopping time of hitting `d` by the real path and the barrier `⊤` is
finite and attained at `d`. -/
private lemma ae_brownian_hit_pair_top {W : Kernel ℝ (ContinuousPath ℝ)} (hw : IsRealBrownianFamily W)
    {e d : ℝ} :
    ∀ᵐ w ∂W e,
      let H := firstHitTimePair (d : EReal) ⊤ (fun t => (w.1 t : EReal))
      H < ⊤ ∧ (w.1 (H.untopD 0) : EReal) = (d : EReal) := by
  filter_upwards [BrownianLevels.start hw e] with w hwstart
  have htop : firstHitTime (⊤ : EReal) (fun t => (w.1 t : EReal)) = ⊤ := by
    unfold firstHitTime
    have hset : {t : ℝ≥0 | (w.1 t : EReal) = ⊤} = ∅ := by
      ext t
      simp [EReal.coe_ne_top]
    rw [hset, Set.image_empty, sInf_empty]
  have hcoe : firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) = firstHitTime d w.1 :=
    BrownianGreen.firstHitTime_coe w.1 d
  have hH : firstHitTimePair (d : EReal) ⊤ (fun t => (w.1 t : EReal)) =
      firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) := by
    simp [firstHitTimePair, htop]
  obtain ⟨t, ht⟩ := hwstart.2.2 d
  have hlt : firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) < ⊤ := by
    rw [hcoe]
    unfold firstHitTime
    have htmem : (t : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' {s | w.1 s = d} :=
      ⟨t, ht, rfl⟩
    exact (sInf_le htmem).trans_lt (WithTop.coe_lt_top t)
  refine ⟨?_, ?_⟩
  · simpa [hH] using hlt
  · have hHne : firstHitTimePair (d : EReal) ⊤ (fun t => (w.1 t : EReal)) ≠ ⊤ :=
      ne_top_of_lt (by simpa [hH] using hlt)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hHne
    have hr' : firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) = (r : WithTop ℝ≥0) := by
      rw [hH] at hr
      exact hr.symm
    have heval := ((firstHitTime_eq_coe_iff (continuous_coe_real_ereal.comp w.2) (d : EReal) r).1 hr').1
    rw [← hr, WithTop.untopD_coe]
    exact heval

/-- Under Brownian motion, if the time-changed path has finite exit time from `(d, ∞)`, then it hits
the finite barrier `d`. -/
private lemma ae_changed_hits_of_finite_exit_top {W : Kernel ℝ (ContinuousPath ℝ)}
    (hbase : SpeedSupport.Base I ν) (hw : IsRealBrownianFamily W)
    {d : ℝ} (hd_int : d ∈ interior I) (hde : d < e)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (d : EReal) ⊤)
    (hTfin : ∀ᵐ w ∂W e,
      firstHitTimePair (d : EReal) ⊤ (TraceContinuity.changed ν w).1 < ⊤) :
    ∀ᵐ w ∂W e, ∃ t : ℝ≥0, (TraceContinuity.changed ν w).1 t = (d : EReal) := by
  have hd : ∀ y : ℝ, (y : EReal) = (d : EReal) ∨ (y : EReal) = ⊤ → y ∈ closure I := by
    intro y hy
    rcases hy with h | h
    · have hy' : y = d := EReal.coe_injective h
      rw [hy']
      exact subset_closure (interior_subset hd_int)
    · exact absurd h (EReal.coe_ne_top y)
  have hexit := TraceExit.exit hbase hw (EReal.coe_le_coe_iff.2 hde.le) (le_top) hc hd
  filter_upwards [hexit, ae_brownian_hit_pair_top hw, hTfin] with w hexit hH hT
  set H := firstHitTimePair (d : EReal) ⊤ (fun t => (w.1 t : EReal))
  set T := firstHitTimePair (d : EReal) ⊤ (TraceContinuity.changed ν w).1
  have hTeq := hexit.2.2 (ne_top_of_lt hT)
  exact ⟨T.untopD 0, by rw [hTeq]; exact hH.2⟩

/-- A finite right endpoint which is not singular for the speed measure is not absorbing. -/
private lemma not_absorbing_of_not_singular_right (hp : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a b : EReal} (hab : a < b)
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (he : e ∈ closure I \ interior I) (hb : (e : EReal) = b)
    (hns : e ∉ ν.singularitySet) : ¬ IsAbsorbingPoint P (e : EReal) := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hSsub : ν.singularitySet ⊆ closure I := (SpeedSupport.facts hbase).2.2.2.1
  have hdisj : Disjoint (interior I) ν.singularitySet := (SpeedSupport.facts hbase).2.2.1
  -- a neighbourhood of `e` of finite mass
  have hns_ne : e ∉ ν.singularitySet := hns
  simp only [MeasureTheory.Measure.singularitySet, Set.mem_ofPred_eq, not_forall] at hns
  push Not at hns
  obtain ⟨U, hU, hUfin⟩ := hns
  obtain ⟨t, htU, htopen, het⟩ := mem_nhds_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 htopen e het
  have hIooU : Set.Ioo (e - ε) (e + ε) ⊆ U := by
    intro x hx
    have hxb : x ∈ Metric.ball e ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact htU (hball hxb)
  obtain ⟨d, hd_int, hde_eps, hde⟩ := exists_interior_lt_of_right_endpoint hab himg hb hε
  have hIccU : Set.Icc d e ⊆ U := by
    intro x hx
    exact hIooU ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfin : ν (Set.Icc d e) < ∞ := (measure_mono hIccU).trans_lt (lt_top_iff_ne_top.2 hUfin)
  -- the exterior barrier `⊤` has zero mass
  have hcl : closure I ⊆ Set.Iic e := closure_subset_Iic_of_right_endpoint hclR hb
  have hν_Ioi : ν (Set.Ioi e) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hν.measure_compl_closure
    intro hmem
    exact not_le_of_gt hy (hcl hmem)
  -- no singular point in `(d, ∞)`
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (d : EReal) ⊤ := by
    intro y hy hmem
    have hy_cl : y ∈ closure I := hSsub hy
    have hy_le : y ≤ e := hcl hy_cl
    have hd_mem : (d : EReal) ∈ Set.Ioo a b := by
      rw [← himg]
      exact ⟨d, hd_int, rfl⟩
    have hdy : (d : EReal) < (y : EReal) := hmem.1
    have hay : a < (y : EReal) := hd_mem.1.trans hdy
    rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.2 hy_le) with hye | hy_lt
    · have hye' : y = e := EReal.coe_injective hye
      exact hns_ne (hye' ▸ hy)
    · have hy_lt_b : (y : EReal) < b := by rwa [← hb]
      have hy_int : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
        rw [himg]
        exact ⟨hay, hy_lt_b⟩
      obtain ⟨z, hz, hzy⟩ := hy_int
      have hzy' : z = y := EReal.coe_injective hzy
      exact Set.disjoint_left.1 hdisj (hzy' ▸ hz) hy
  -- the Green integral is finite
  have hgreen : ∫⁻ y, intervalGreenFunction (d : EReal) ⊤ e y ∂ν < ∞ :=
    lintegral_green_top_right_lt_top hbase hclR hb hfin
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  -- `ExitPotential.potential` with the exterior barrier `⊤`
  have hpot := ExitPotential.potential hbase hw (EReal.coe_le_coe_iff.2 hde.le) (le_top) hc
    (by
      intro y hy
      rcases hy with h | h
      · have hy' : y = d := EReal.coe_injective h
        rw [hy']
        exact subset_closure (interior_subset hd_int)
      · exact absurd h (EReal.coe_ne_top y))
    (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_congr fun w => setLIntegral_one_lt_exit _] at hpot
  simp only [mul_one] at hpot
  -- push finiteness to almost every `w`
  have hTfin : ∀ᵐ w ∂W e,
      firstHitTimePair (d : EReal) ⊤ (TraceContinuity.changed ν w).1 < ⊤ := by
    have hmeas : Measurable fun w : ContinuousPath ℝ =>
        timeToENNReal (firstHitTimePair (d : EReal) ⊤ (TraceContinuity.changed ν w).1) :=
      (Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
        (fun t => (HitEvents.hit_pair (d : EReal) ⊤).measurable' measurableSet_Ioi)).comp
        (TraceContinuity.meas ν)
    have hlt : ∫⁻ w, timeToENNReal (firstHitTimePair (d : EReal) ⊤ (TraceContinuity.changed ν w).1) ∂W e < ∞ := by
      rw [hpot]
      exact hgreen
    filter_upwards [ae_lt_top hmeas hlt.ne] with w hwlt
    exact (timeToENNReal_lt_top_iff _).1 hwlt
  -- the time-changed path hits `d`
  have hhitW : ∀ᵐ w ∂W e, ∃ t : ℝ≥0, (TraceContinuity.changed ν w).1 t = (d : EReal) :=
    ae_changed_hits_of_finite_exit_top hbase hw hd_int hde hc hTfin
  -- the set of paths constantly equal to `e` at rational times is measurable
  let Srat : Set (ContinuousPath EReal) := {ω | ∀ q : ℚ≥0, ω.1 (q : ℝ≥0) = (e : EReal)}
  have hSrat : MeasurableSet Srat := by
    rw [show Srat = ⋂ q : ℚ≥0, {ω : ContinuousPath EReal | ω.1 (q : ℝ≥0) = (e : EReal)} by
      ext ω; simp [Srat]]
    exact MeasurableSet.iInter fun q =>
      ((measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe) (measurableSet_singleton _)
  have hdense : Dense (Set.range ((↑) : ℚ≥0 → ℝ≥0)) := TraceContinuity.denseRange_nnratCast
  have hnotS : ∀ᵐ w ∂W e, (TraceContinuity.changed ν w) ∈ Sratᶜ := by
    filter_upwards [hhitW] with w hw_hit
    intro hmem
    obtain ⟨t, ht⟩ := hw_hit
    have hconst : ∀ s : ℝ≥0, (TraceContinuity.changed ν w).1 s = (e : EReal) := by
      have hcont : Continuous fun s : ℝ≥0 => (TraceContinuity.changed ν w).1 s :=
        (TraceContinuity.changed ν w).2
      exact congrFun (Continuous.ext_on hdense hcont continuous_const (fun s hs => by
        obtain ⟨q, -, rfl⟩ := hs
        exact hmem q)) 
    have hde' : (d : EReal) = (e : EReal) := by
      rw [← ht, hconst t]
    exact hde.ne (EReal.coe_injective hde')
  have hlaw := NaturalClock.law hν hbase hw he.1
  have hnotP : ∀ᵐ ω ∂P (e : EReal), ω ∉ Srat := by
    rw [hlaw]
    exact (ae_map_iff (TraceContinuity.meas ν).aemeasurable hSrat.compl).2 hnotS
  have hnotconst : ∀ᵐ ω ∂P (e : EReal), ¬ ∀ t : ℝ≥0, ω.1 t = (e : EReal) := by
    filter_upwards [hnotP] with ω hω hall
    exact hω (fun q => hall (q : ℝ≥0))
  exact not_isAbsorbingPoint_of_ae_not (hp.isMarkovKernel.isProbabilityMeasure (e : EReal)) hnotconst

/-- On the left of a finite left endpoint `e`, the Green function of the interval `(-∞, d)` is
bounded by a constant outside a null exterior half-line. -/
private lemma lintegral_green_bot_left_lt_top {a b : EReal}
    (hbase : SpeedSupport.Base I ν) (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (ha : (e : EReal) = a) {d : ℝ} (hfin : ν (Set.Icc e d) < ∞) :
    ∫⁻ y, intervalGreenFunction ⊥ (d : EReal) e y ∂ν < ∞ := by
  have hcl : closure I ⊆ Set.Ici e := closure_subset_Ici_of_left_endpoint hclR ha
  have hν_cl : ν (closure I)ᶜ = 0 := hbase.2.2.1
  have hν_Iio : ν (Set.Iio e) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hν_cl
    intro hmem
    exact not_le_of_gt hy (hcl hmem)
  have hg_eq : ∀ y : ℝ, intervalGreenFunction ⊥ (d : EReal) e y = ENNReal.ofReal (2 * (d - max e y)) := by
    intro y
    simp [intervalGreenFunction]
  have hae : ∀ᵐ y ∂ν, intervalGreenFunction ⊥ (d : EReal) e y ≤
      (Set.Icc e d).indicator (fun _ => ENNReal.ofReal (2 * (d - e))) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν_Iio] with y hy
    by_cases hyd : d < y
    · have hg0 : intervalGreenFunction ⊥ (d : EReal) e y = 0 := by
        rw [hg_eq, max_eq_right (le_of_not_gt (by simpa using hy)), ENNReal.ofReal_eq_zero.2 (by linarith)]
      rw [hg0]
      exact zero_le
    · have hyed : y ≤ d := le_of_not_gt hyd
      have hye : e ≤ y := le_of_not_gt hy
      have hyIcc : y ∈ Set.Icc e d := ⟨hye, hyed⟩
      rw [Set.indicator_of_mem hyIcc, hg_eq y, max_eq_right hye]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ y, intervalGreenFunction ⊥ (d : EReal) e y ∂ν
      ≤ ∫⁻ y, (Set.Icc e d).indicator (fun _ => ENNReal.ofReal (2 * (d - e))) y ∂ν :=
        lintegral_mono_ae hae
    _ = ∫⁻ y in Set.Icc e d, ENNReal.ofReal (2 * (d - e)) ∂ν := by
        rw [lintegral_indicator measurableSet_Icc]
    _ = ENNReal.ofReal (2 * (d - e)) * ν (Set.Icc e d) := by
        rw [setLIntegral_const]
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- Under Brownian motion, the stopping time of hitting `d` by the real path and the barrier `⊥` is
finite and attained at `d`. -/
private lemma ae_brownian_hit_pair_bot {W : Kernel ℝ (ContinuousPath ℝ)} (hw : IsRealBrownianFamily W)
    {e d : ℝ} :
    ∀ᵐ w ∂W e,
      let H := firstHitTimePair ⊥ (d : EReal) (fun t => (w.1 t : EReal))
      H < ⊤ ∧ (w.1 (H.untopD 0) : EReal) = (d : EReal) := by
  filter_upwards [BrownianLevels.start hw e] with w hwstart
  have hbot : firstHitTime (⊥ : EReal) (fun t => (w.1 t : EReal)) = ⊤ := by
    unfold firstHitTime
    have hset : {t : ℝ≥0 | (w.1 t : EReal) = ⊥} = ∅ := by
      ext t
      simp [EReal.coe_ne_bot]
    rw [hset, Set.image_empty, sInf_empty]
  have hcoe : firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) = firstHitTime d w.1 :=
    BrownianGreen.firstHitTime_coe w.1 d
  have hH : firstHitTimePair ⊥ (d : EReal) (fun t => (w.1 t : EReal)) =
      firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) := by
    simp [firstHitTimePair, hbot]
  obtain ⟨t, ht⟩ := hwstart.2.2 d
  have hlt : firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) < ⊤ := by
    rw [hcoe]
    unfold firstHitTime
    have htmem : (t : WithTop ℝ≥0) ∈ (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' {s | w.1 s = d} :=
      ⟨t, ht, rfl⟩
    exact (sInf_le htmem).trans_lt (WithTop.coe_lt_top t)
  refine ⟨?_, ?_⟩
  · simpa [hH] using hlt
  · have hHne : firstHitTimePair ⊥ (d : EReal) (fun t => (w.1 t : EReal)) ≠ ⊤ :=
      ne_top_of_lt (by simpa [hH] using hlt)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hHne
    have hr' : firstHitTime (d : EReal) (fun t => (w.1 t : EReal)) = (r : WithTop ℝ≥0) := by
      rw [hH] at hr
      exact hr.symm
    have heval := ((firstHitTime_eq_coe_iff (continuous_coe_real_ereal.comp w.2) (d : EReal) r).1 hr').1
    rw [← hr, WithTop.untopD_coe]
    exact heval

/-- Under Brownian motion, if the time-changed path has finite exit time from `(-∞, d)`, then it
hits the finite barrier `d`. -/
private lemma ae_changed_hits_of_finite_exit_bot {W : Kernel ℝ (ContinuousPath ℝ)}
    (hbase : SpeedSupport.Base I ν) (hw : IsRealBrownianFamily W)
    {d : ℝ} (hd_int : d ∈ interior I) (hed : e < d)
    (hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo ⊥ (d : EReal))
    (hTfin : ∀ᵐ w ∂W e,
      firstHitTimePair ⊥ (d : EReal) (TraceContinuity.changed ν w).1 < ⊤) :
    ∀ᵐ w ∂W e, ∃ t : ℝ≥0, (TraceContinuity.changed ν w).1 t = (d : EReal) := by
  have hd : ∀ y : ℝ, (y : EReal) = ⊥ ∨ (y : EReal) = (d : EReal) → y ∈ closure I := by
    intro y hy
    rcases hy with h | h
    · exact absurd h (EReal.coe_ne_bot y)
    · have hy' : y = d := EReal.coe_injective h
      rw [hy']
      exact subset_closure (interior_subset hd_int)
  have hexit := TraceExit.exit hbase hw bot_le (EReal.coe_le_coe_iff.2 hed.le) hc hd
  filter_upwards [hexit, ae_brownian_hit_pair_bot hw (e := e) (d := d), hTfin] with w hexit hH hT
  set H := firstHitTimePair ⊥ (d : EReal) (fun t => (w.1 t : EReal))
  set T := firstHitTimePair ⊥ (d : EReal) (TraceContinuity.changed ν w).1
  have hTeq := hexit.2.2 (ne_top_of_lt hT)
  exact ⟨T.untopD 0, by rw [hTeq]; exact hH.2⟩

/-- A finite left endpoint which is not singular for the speed measure is not absorbing. -/
private lemma not_absorbing_of_not_singular_left (hp : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a b : EReal} (hab : a < b)
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (he : e ∈ closure I \ interior I) (ha : (e : EReal) = a)
    (hns : e ∉ ν.singularitySet) : ¬ IsAbsorbingPoint P (e : EReal) := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hSsub : ν.singularitySet ⊆ closure I := (SpeedSupport.facts hbase).2.2.2.1
  have hdisj : Disjoint (interior I) ν.singularitySet := (SpeedSupport.facts hbase).2.2.1
  have hns_ne : e ∉ ν.singularitySet := hns
  simp only [MeasureTheory.Measure.singularitySet, Set.mem_ofPred_eq, not_forall] at hns
  push Not at hns
  obtain ⟨U, hU, hUfin⟩ := hns
  obtain ⟨t, htU, htopen, het⟩ := mem_nhds_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 htopen e het
  have hIooU : Set.Ioo (e - ε) (e + ε) ⊆ U := by
    intro x hx
    have hxb : x ∈ Metric.ball e ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact htU (hball hxb)
  obtain ⟨d, hd_int, hed, hde_eps⟩ := exists_interior_gt_of_left_endpoint hab himg ha hε
  have hIccU : Set.Icc e d ⊆ U := by
    intro x hx
    exact hIooU ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfin : ν (Set.Icc e d) < ∞ := (measure_mono hIccU).trans_lt (lt_top_iff_ne_top.2 hUfin)
  have hcl : closure I ⊆ Set.Ici e := closure_subset_Ici_of_left_endpoint hclR ha
  -- no singular point in `(-∞, d)`
  have hc : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo ⊥ (d : EReal) := by
    intro y hy hmem
    have hy_cl : y ∈ closure I := hSsub hy
    have hy_ge : e ≤ y := hcl hy_cl
    have hd_mem : (d : EReal) ∈ Set.Ioo a b := by
      rw [← himg]
      exact ⟨d, hd_int, rfl⟩
    have hyd : (y : EReal) < (d : EReal) := hmem.2
    have hy_lt_b : (y : EReal) < b := hyd.trans hd_mem.2
    rcases eq_or_lt_of_le (EReal.coe_le_coe_iff.2 hy_ge) with hey | he_lt
    · have hey' : y = e := (EReal.coe_injective hey).symm
      exact hns_ne (hey' ▸ hy)
    · have ha_y : a < (y : EReal) := by
        rw [← ha]
        exact he_lt
      have hy_int : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
        rw [himg]
        exact ⟨ha_y, hy_lt_b⟩
      obtain ⟨z, hz, hzy⟩ := hy_int
      have hzy' : z = y := EReal.coe_injective hzy
      exact Set.disjoint_left.1 hdisj (hzy' ▸ hz) hy
  have hgreen : ∫⁻ y, intervalGreenFunction ⊥ (d : EReal) e y ∂ν < ∞ :=
    lintegral_green_bot_left_lt_top hbase hclR ha hfin
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hpot := ExitPotential.potential hbase hw bot_le (EReal.coe_le_coe_iff.2 hed.le) hc
    (by
      intro y hy
      rcases hy with h | h
      · exact absurd h (EReal.coe_ne_bot y)
      · have hy' : y = d := EReal.coe_injective h
        rw [hy']
        exact subset_closure (interior_subset hd_int))
    (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_congr fun w => setLIntegral_one_lt_exit _] at hpot
  simp only [mul_one] at hpot
  have hTfin : ∀ᵐ w ∂W e,
      firstHitTimePair ⊥ (d : EReal) (TraceContinuity.changed ν w).1 < ⊤ := by
    have hmeas : Measurable fun w : ContinuousPath ℝ =>
        timeToENNReal (firstHitTimePair ⊥ (d : EReal) (TraceContinuity.changed ν w).1) :=
      (Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
        (fun t => (HitEvents.hit_pair ⊥ (d : EReal)).measurable' measurableSet_Ioi)).comp
        (TraceContinuity.meas ν)
    have hlt : ∫⁻ w, timeToENNReal (firstHitTimePair ⊥ (d : EReal) (TraceContinuity.changed ν w).1) ∂W e < ∞ := by
      rw [hpot]
      exact hgreen
    filter_upwards [ae_lt_top hmeas hlt.ne] with w hwlt
    exact (timeToENNReal_lt_top_iff _).1 hwlt
  have hhitW : ∀ᵐ w ∂W e, ∃ t : ℝ≥0, (TraceContinuity.changed ν w).1 t = (d : EReal) :=
    ae_changed_hits_of_finite_exit_bot hbase hw hd_int hed hc hTfin
  let Srat : Set (ContinuousPath EReal) := {ω | ∀ q : ℚ≥0, ω.1 (q : ℝ≥0) = (e : EReal)}
  have hSrat : MeasurableSet Srat := by
    rw [show Srat = ⋂ q : ℚ≥0, {ω : ContinuousPath EReal | ω.1 (q : ℝ≥0) = (e : EReal)} by
      ext ω; simp [Srat]]
    exact MeasurableSet.iInter fun q =>
      ((measurable_pi_apply (q : ℝ≥0)).comp measurable_subtype_coe) (measurableSet_singleton _)
  have hdense : Dense (Set.range ((↑) : ℚ≥0 → ℝ≥0)) := by
    refine dense_of_exists_between fun a' b' hab' => ?_
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab')
    have hq : 0 ≤ q := by exact_mod_cast (a'.2.trans haq.le)
    lift q to ℚ≥0 using hq
    exact ⟨q, ⟨q, rfl⟩, by rw [← NNReal.coe_lt_coe]; exact_mod_cast haq, by rw [← NNReal.coe_lt_coe]; exact_mod_cast hqb⟩
  have hnotS : ∀ᵐ w ∂W e, (TraceContinuity.changed ν w) ∈ Sratᶜ := by
    filter_upwards [hhitW] with w hw_hit hmem
    obtain ⟨t, ht⟩ := hw_hit
    have hconst : ∀ s : ℝ≥0, (TraceContinuity.changed ν w).1 s = (e : EReal) := by
      have hcont : Continuous fun s : ℝ≥0 => (TraceContinuity.changed ν w).1 s :=
        (TraceContinuity.changed ν w).2
      exact congrFun (Continuous.ext_on hdense hcont continuous_const (fun s hs => by
        obtain ⟨q, -, rfl⟩ := hs
        exact hmem q))
    have hde' : (d : EReal) = (e : EReal) := by
      rw [← ht, hconst t]
    exact (ne_of_gt hed) (EReal.coe_injective hde')
  have hlaw := NaturalClock.law hν hbase hw he.1
  have hnotP : ∀ᵐ ω ∂P (e : EReal), ω ∉ Srat := by
    rw [hlaw]
    exact (ae_map_iff (TraceContinuity.meas ν).aemeasurable hSrat.compl).2 hnotS
  have hnotconst : ∀ᵐ ω ∂P (e : EReal), ¬ ∀ t : ℝ≥0, ω.1 t = (e : EReal) := by
    filter_upwards [hnotP] with ω hω hall
    exact hω (fun q => hall (q : ℝ≥0))
  exact not_isAbsorbingPoint_of_ae_not (hp.isMarkovKernel.isProbabilityMeasure (e : EReal)) hnotconst

/-- Inside the interior of `I` there is an interior point strictly to the left of a given interior
point. -/
private lemma exists_interior_lt_of_mem_interior {a b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) {x : ℝ} (hx : x ∈ interior I) :
    ∃ c ∈ interior I, c < x := by
  have hx' : (x : EReal) ∈ Set.Ioo a b := by
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  have hax : a < (x : EReal) := hx'.1
  obtain ⟨m, ham, hmx⟩ : ∃ m : ℝ, a < (m : EReal) ∧ m < x := by
    by_cases ha : a = ⊥
    · refine ⟨x - 1, ?_, by linarith⟩
      rw [ha]
      exact bot_lt_iff_ne_bot.2 (EReal.coe_ne_bot _)
    · have hat : a ≠ ⊤ := ne_top_of_lt hax
      have har : (a.toReal : EReal) = a := EReal.coe_toReal hat ha
      have ha' : a.toReal < x := by
        have h' := hax
        rw [← har] at h'
        exact EReal.coe_lt_coe_iff.1 h'
      refine ⟨(a.toReal + x) / 2, ?_, by linarith⟩
      calc a = (a.toReal : EReal) := har.symm
        _ < ((a.toReal + x) / 2 : ℝ) := EReal.coe_lt_coe_iff.2 (by linarith)
  have hm_mem : (m : EReal) ∈ Set.Ioo a b :=
    ⟨ham, (EReal.coe_lt_coe_iff.2 hmx).trans hx'.2⟩
  have hm_int : (m : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [himg]
  obtain ⟨z, hz, hzm⟩ := hm_int
  have hzm' : z = m := EReal.coe_injective hzm
  exact ⟨m, hzm' ▸ hz, hmx⟩

/-- Inside the interior of `I` there is an interior point strictly to the right of a given interior
point. -/
private lemma exists_interior_gt_of_mem_interior {a b : EReal}
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b) {x : ℝ} (hx : x ∈ interior I) :
    ∃ c ∈ interior I, x < c := by
  have hx' : (x : EReal) ∈ Set.Ioo a b := by
    rw [← himg]
    exact ⟨x, hx, rfl⟩
  have hxb : (x : EReal) < b := hx'.2
  obtain ⟨m, hxm, hmb⟩ : ∃ m : ℝ, x < m ∧ (m : EReal) < b := by
    by_cases hb : b = ⊤
    · refine ⟨x + 1, by linarith, ?_⟩
      rw [hb]
      exact lt_top_iff_ne_top.2 (EReal.coe_ne_top _)
    · have hbne : b ≠ ⊥ := ne_bot_of_gt hxb
      have hbr : (b.toReal : EReal) = b := EReal.coe_toReal hb hbne
      have hb' : x < b.toReal := by
        have h' := hxb
        rw [← hbr] at h'
        exact EReal.coe_lt_coe_iff.1 h'
      refine ⟨(x + b.toReal) / 2, by linarith, ?_⟩
      calc (((x + b.toReal) / 2 : ℝ) : EReal) = ((x + b.toReal) / 2 : ℝ) := rfl
        _ < (b.toReal : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
        _ = b := hbr
  have hm_mem : (m : EReal) ∈ Set.Ioo a b :=
    ⟨hx'.1.trans (EReal.coe_lt_coe_iff.2 hxm), hmb⟩
  have hm_int : (m : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [himg]
  obtain ⟨z, hz, hzm⟩ := hm_int
  have hzm' : z = m := EReal.coe_injective hzm
  exact ⟨m, hzm' ▸ hz, hxm⟩

/-- Hitting a target `e` by time `r + t` has probability at least the product of hitting an
intermediate state `z` by time `r` and, from `z`, hitting `e` by time `t`. -/
private lemma measure_firstHitTime_le_add (h : IsDiffusion I P) (x z e : EReal) (r t : ℝ≥0) :
    P x {w | firstHitTime e w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} ≥
      P x {w | firstHitTime z w.1 ≤ (r : WithTop ℝ≥0)} *
        P z {w | firstHitTime e w.1 ≤ (t : WithTop ℝ≥0)} := by
  have := h.isMarkovKernel
  let τ : ContinuousPath EReal → WithTop ℝ≥0 := fun w => firstHitTime z w.1
  have hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ := HitEvents.hit z
  let F : Set (ContinuousPath EReal) := {w | τ w ≤ (r : WithTop ℝ≥0)}
  have hF : MeasurableSet[hτ.ambientSpace] F :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ measurableSet_Iic
  have hFm : MeasurableSet F := hF.1
  let G : Set (ContinuousPath EReal) := {w | firstHitTime e w.1 ≤ (t : WithTop ℝ≥0)}
  have hG : MeasurableSet G := (HitEvents.hit e).measurable' measurableSet_Iic
  let g : ContinuousPath EReal → ℝ≥0∞ := G.indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hG
  let θ : ContinuousPath EReal → ContinuousPath EReal := fun w => w.shift ((τ w).untopD 0)
  have hθ : Measurable θ := measurable_shift_time hτ
  have hFθ : MeasurableSet (F ∩ θ ⁻¹' G) := hFm.inter (hG.preimage hθ)
  have hrestart := Restart.restart h x hτ hF (fun w hw => ne_top_of_le_ne_top WithTop.coe_ne_top hw) hg
  have hLHS : ∫⁻ w in F, g (θ w) ∂P x = P x (F ∩ θ ⁻¹' G) := by
    rw [← lintegral_indicator hFm]
    have hpt : ∀ w : ContinuousPath EReal,
        F.indicator (fun w => g (θ w)) w = (F ∩ θ ⁻¹' G).indicator (fun _ => (1 : ℝ≥0∞)) w := by
      intro w
      by_cases hwF : w ∈ F
      · rw [Set.indicator_of_mem hwF]
        by_cases hwG : θ w ∈ G
        · have hmem : w ∈ F ∩ θ ⁻¹' G := ⟨hwF, hwG⟩
          rw [Set.indicator_of_mem hmem]
          simp [g, hwG]
        · have hmem : w ∉ F ∩ θ ⁻¹' G := fun h => hwG h.2
          rw [Set.indicator_of_notMem hmem]
          simp [g, hwG, Set.indicator_of_notMem]
      · rw [Set.indicator_of_notMem hwF]
        have hmem : w ∉ F ∩ θ ⁻¹' G := fun h => hwF h.1
        rw [Set.indicator_of_notMem hmem]
    rw [lintegral_congr hpt]
    exact lintegral_indicator_one hFθ
  have hinner : ∫⁻ w in F, ∫⁻ v, g v ∂P (w.1 ((τ w).untopD 0)) ∂P x =
      P z {w | firstHitTime e w.1 ≤ (t : WithTop ℝ≥0)} * P x F := by
    have hpt : ∀ w ∈ F, ∫⁻ v, g v ∂P (w.1 ((τ w).untopD 0)) =
        P z {w | firstHitTime e w.1 ≤ (t : WithTop ℝ≥0)} := by
      intro w hw
      have hne : τ w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hw
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
      have hws : w.1 ((τ w).untopD 0) = z := by
        rw [← hs, WithTop.untopD_coe]
        exact ((firstHitTime_eq_coe_iff w.2 z s).1 hs.symm).1
      rw [hws]
      have hgG : ∫⁻ v, g v ∂P z = P z G := by
        change ∫⁻ v, G.indicator (1 : ContinuousPath EReal → ℝ≥0∞) v ∂P z = P z G
        exact lintegral_indicator_one hG
      rw [hgG]
    rw [setLIntegral_congr_fun hFm hpt, setLIntegral_const]
  have hsub : F ∩ θ ⁻¹' G ⊆ {w | firstHitTime e w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
    intro w hw
    rcases hw with ⟨hwF, hwG⟩
    have hne : τ w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hwF
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hne
    have hwF' : τ w ≤ (r : WithTop ℝ≥0) := hwF
    have hsle : s ≤ r := by
      rw [← hs] at hwF'
      exact WithTop.coe_le_coe.1 hwF'
    have hθeq : θ w = w.shift s := by
      dsimp only [θ]
      rw [← hs, WithTop.untopD_coe]
    have hwG' : firstHitTime e (w.shift s).1 ≤ (t : WithTop ℝ≥0) := by
      change θ w ∈ G at hwG
      rwa [hθeq] at hwG
    have hfin : firstHitTime e (w.shift s).1 < ⊤ := hwG'.trans_lt (WithTop.coe_lt_top t)
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 hfin.ne
    have hule : u ≤ t := by
      rw [← hu] at hwG'
      exact WithTop.coe_le_coe.1 hwG' 
    have hwval : w.1 (u + s) = e := ((firstHitTime_eq_coe_iff (w.shift s).2 e u).1 hu.symm).1
    have hle : (u + s : ℝ≥0) ≤ r + t := by
      calc u + s ≤ t + r := add_le_add hule hsle
        _ = r + t := add_comm t r
    unfold firstHitTime
    have htmem : (u + s : WithTop ℝ≥0) ∈ (fun q : ℝ≥0 ↦ (q : WithTop ℝ≥0)) '' {q | w.1 q = e} :=
      ⟨u + s, hwval, rfl⟩
    exact (sInf_le htmem).trans (WithTop.coe_le_coe.2 hle)
  calc P x {w | firstHitTime e w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)}
      ≥ P x (F ∩ θ ⁻¹' G) := measure_mono hsub
    _ = ∫⁻ w in F, g (θ w) ∂P x := hLHS.symm
    _ = ∫⁻ w in F, ∫⁻ v, g v ∂P (w.1 ((τ w).untopD 0)) ∂P x := hrestart
    _ = P z {w | firstHitTime e w.1 ≤ (t : WithTop ℝ≥0)} * P x F := hinner
    _ = P x {w | firstHitTime z w.1 ≤ (r : WithTop ℝ≥0)} * P z {w | firstHitTime e w.1 ≤ (t : WithTop ℝ≥0)} := by
        rw [mul_comm]

/-- A finite Green integral on `(c, e)` yields a neighbourhood of the right endpoint `e` with finite
first moment. -/
private lemma exists_nhds_lintegral_enorm_lt_top_of_green_finite_right {c x0 e : ℝ}
    (hcx0 : c < x0) (hx0e : x0 < e) (hν_Ioi : ν (Set.Ioi e) = 0)
    (hgreen : ∫⁻ y, intervalGreenFunction (c : EReal) (e : EReal) x0 y ∂ν < ∞) :
    ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞ := by
  have hdiff : 0 < e - c := sub_pos.2 (lt_trans hcx0 hx0e)
  set κ : ℝ := 2 * (x0 - c) / (e - c) with hκdef
  have hκpos : 0 < κ := by
    rw [hκdef]
    positivity
  let U : Set ℝ := Set.Ioo x0 (e + 1)
  have hU_nhds : U ∈ 𝓝 e := Ioo_mem_nhds hx0e (by linarith)
  have hν_e1 : ν (Set.Ioo e (e + 1)) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hν_Ioi
    exact hy.1
  have hae_eq : ∀ᵐ y ∂ν, U.indicator (fun y : ℝ => ‖y - e‖ₑ) y =
      (Set.Ioo x0 e).indicator (fun y : ℝ => ‖y - e‖ₑ) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν_e1] with y hy
    by_cases hUIoo : y ∈ Set.Ioo x0 e
    · have hU : y ∈ U := ⟨hUIoo.1, by linarith [hUIoo.2]⟩
      rw [Set.indicator_of_mem hU, Set.indicator_of_mem hUIoo]
    · have hUind : U.indicator (fun y : ℝ => ‖y - e‖ₑ) y = 0 := by
        by_cases hyU : y ∈ U
        · rw [Set.indicator_of_mem hyU]
          have hyge : e ≤ y := le_of_not_gt (fun hlt => hUIoo ⟨hyU.1, hlt⟩)
          have hyeq : y = e := by
            by_contra hne
            exact hy ⟨lt_of_le_of_ne hyge (Ne.symm hne), hyU.2⟩
          simp [hyeq]
        · rw [Set.indicator_of_notMem hyU]
      rw [hUind, Set.indicator_of_notMem hUIoo]
  have hUeq : ∫⁻ y in U, ‖y - e‖ₑ ∂ν = ∫⁻ y in Set.Ioo x0 e, ‖y - e‖ₑ ∂ν := by
    rw [← lintegral_indicator measurableSet_Ioo (μ := ν) (s := U) (f := fun y : ℝ => ‖y - e‖ₑ)]
    rw [← lintegral_indicator measurableSet_Ioo (μ := ν) (s := Set.Ioo x0 e) (f := fun y : ℝ => ‖y - e‖ₑ)]
    exact lintegral_congr_ae hae_eq
  have hpt : ∀ y ∈ Set.Ioo x0 e,
      ‖y - e‖ₑ = (ENNReal.ofReal κ)⁻¹ * intervalGreenFunction (c : EReal) (e : EReal) x0 y := by
    intro y hy
    have hye : y < e := hy.2
    have hg : intervalGreenFunction (c : EReal) (e : EReal) x0 y =
        ENNReal.ofReal (κ * (e - y)) := by
      simp only [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot c), ite_eq_right (EReal.coe_ne_top e),
        EReal.toReal_coe, min_eq_left hy.1.le, max_eq_right hy.1.le]
      congr 1
      rw [hκdef]
      field_simp [ne_of_gt hdiff]
    rw [hg, ENNReal.ofReal_mul (le_of_lt hκpos), ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 hκpos) ENNReal.ofReal_ne_top, one_mul,
      Real.enorm_eq_ofReal_abs, abs_of_neg (by linarith : y - e < 0), neg_sub]
  have hIoo_eq : ∫⁻ y in Set.Ioo x0 e, ‖y - e‖ₑ ∂ν =
      (ENNReal.ofReal κ)⁻¹ * ∫⁻ y in Set.Ioo x0 e,
        intervalGreenFunction (c : EReal) (e : EReal) x0 y ∂ν := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
    have hr : (ENNReal.ofReal κ)⁻¹ ≠ ∞ :=
      (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hκpos)).ne
    exact lintegral_const_mul' _ _ hr
  refine ⟨U, hU_nhds, ?_⟩
  rw [hUeq, hIoo_eq]
  have hmono : ∫⁻ y in Set.Ioo x0 e, intervalGreenFunction (c : EReal) (e : EReal) x0 y ∂ν ≤
      ∫⁻ y, intervalGreenFunction (c : EReal) (e : EReal) x0 y ∂ν := by
    simpa using lintegral_mono_set (Set.subset_univ (Set.Ioo x0 e))
  have hκ_inv_lt : (ENNReal.ofReal κ)⁻¹ < ∞ :=
    ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hκpos)
  exact (mul_le_mul_of_nonneg_left hmono zero_le).trans_lt (ENNReal.mul_lt_top hκ_inv_lt hgreen)

/-- A finite right endpoint which is accessible has a finite first moment for the speed measure in
some neighbourhood. -/
private lemma moment_of_accessible_right (hp : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a b : EReal}
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (he : e ∈ closure I \ interior I) (hb : (e : EReal) = b)
    (hacc : IsAccessiblePoint I P e) :
    ∃ U ∈ 𝓝 e, (∫⁻ y in U, ‖y - e‖ₑ ∂ν) < ∞ := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hSsub : ν.singularitySet ⊆ closure I := (SpeedSupport.facts hbase).2.2.2.1
  have hdisj : Disjoint (interior I) ν.singularitySet := (SpeedSupport.facts hbase).2.2.1
  have hcl : closure I ⊆ Set.Iic e := closure_subset_Iic_of_right_endpoint hclR hb
  have hν_Ioi : ν (Set.Ioi e) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hν.measure_compl_closure
    intro hmem
    exact not_le_of_gt hy (hcl hmem)
  obtain ⟨x0, hx0_int, hx0_acc⟩ := hacc
  have hx0_lt_e : x0 < e := interior_subset_Iio_of_right_endpoint himg hb hx0_int
  obtain ⟨t, ht0⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hx0_acc
  obtain ⟨c, hc_int, hcx0⟩ := exists_interior_lt_of_mem_interior himg hx0_int
  have hreg : P (c : EReal) {w | firstHitTime (x0 : EReal) w.1 < ⊤} ≠ 0 :=
    hp.measure_firstHitTime_ne_zero c hc_int x0 (interior_subset hx0_int)
  obtain ⟨r, hr0⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hreg
  set δ : ℝ≥0∞ := P (x0 : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} with hδdef
  set δ' : ℝ≥0∞ := P (c : EReal) {w | firstHitTime (x0 : EReal) w.1 ≤ (r : WithTop ℝ≥0)} with hδ'def
  have hδpos : 0 < δ := pos_iff_ne_zero.2 ht0
  have hδ'pos : 0 < δ' := pos_iff_ne_zero.2 hr0
  set d : ℝ≥0∞ := min δ (δ * δ') with hddef
  have hdpos : 0 < d := lt_min hδpos (ENNReal.mul_pos ht0 hr0)
  have hkey : ∀ y ∈ Set.Icc c e, d ≤ P (y : EReal)
      {w | firstHitTimePair (c : EReal) (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
    intro y hy
    rcases le_total y x0 with hyx0 | hx0y
    · have hyu : (y : EReal) ∈ Set.uIcc (c : EReal) (x0 : EReal) := by
        rw [Set.uIcc_of_le (EReal.coe_le_coe_iff.2 hcx0.le), Set.mem_Icc]
        exact ⟨EReal.coe_le_coe_iff.2 hy.1, EReal.coe_le_coe_iff.2 hyx0⟩
      have hpass := UniformTrials.pass hp.toIsDiffusion hyu r
      have h2 := measure_firstHitTime_le_add hp.toIsDiffusion (y : EReal) (x0 : EReal) (e : EReal) r t
      have hmul : δ * δ' ≤ P (y : EReal)
          {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
        calc δ * δ' = δ' * δ := mul_comm δ δ'
          _ ≤ P (y : EReal) {w | firstHitTime (x0 : EReal) w.1 ≤ (r : WithTop ℝ≥0)} * δ :=
              mul_le_mul_left hpass δ
          _ = P (y : EReal) {w | firstHitTime (x0 : EReal) w.1 ≤ (r : WithTop ℝ≥0)} *
              P (x0 : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} := by
              rw [hδdef]
          _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := h2
      calc d ≤ δ * δ' := min_le_right δ (δ * δ')
        _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := hmul
        _ ≤ P (y : EReal) {w | firstHitTimePair (c : EReal) (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
            refine measure_mono (fun w hw => ?_)
            change firstHitTimePair (c : EReal) (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)
            exact (min_le_right _ _).trans hw
    · have hyu : (y : EReal) ∈ Set.uIcc (x0 : EReal) (e : EReal) := by
        rw [Set.uIcc_of_le (EReal.coe_le_coe_iff.2 hx0_lt_e.le), Set.mem_Icc]
        exact ⟨EReal.coe_le_coe_iff.2 hx0y, EReal.coe_le_coe_iff.2 hy.2⟩
      have hpass := UniformTrials.pass hp.toIsDiffusion hyu t
      have hδy : δ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} := hpass
      calc d ≤ δ := min_le_left δ (δ * δ')
        _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} := hδy
        _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
            refine measure_mono (fun w hw => ?_)
            exact hw.trans (WithTop.coe_le_coe.2 (le_add_of_nonneg_left (bot_le : (0 : ℝ≥0) ≤ r)))
        _ ≤ P (y : EReal) {w | firstHitTimePair (c : EReal) (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
            refine measure_mono (fun w hw => ?_)
            change firstHitTimePair (c : EReal) (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)
            exact (min_le_right _ _).trans hw
  let D : Set EReal := (↑) '' Set.Icc c e
  have hD_eq : D = Set.Icc (c : EReal) (e : EReal) := by
    change (↑) '' Set.Icc c e = Set.Icc (c : EReal) (e : EReal)
    rw [EReal.image_coe_Icc]
  have hs : ∀ x ∈ D, ∀ᵐ w ∂P x, ∀ t0 : ℝ≥0, (t0 : WithTop ℝ≥0) <
      firstHitTimePair (c : EReal) (e : EReal) w.1 →
      w.1 t0 ∈ D ∧ firstHitTimePair (c : EReal) (e : EReal) w.1 =
        t0 + firstHitTimePair (c : EReal) (e : EReal) (w.shift t0).1 := by
    rintro x ⟨y, hy, rfl⟩
    filter_upwards [hp.ae_eval_zero (y : EReal)] with w hw t0 ht0
    have hw0 : w.1 0 ∈ Set.Icc (c : EReal) (e : EReal) := by
      rw [hw]
      exact ⟨EReal.coe_le_coe_iff.2 hy.1, EReal.coe_le_coe_iff.2 hy.2⟩
    have hinside := HitEvents.inside w hw0 ht0
    refine ⟨?_, HitEvents.residual_pair w (c : EReal) (e : EReal) t0 ht0.le⟩
    rw [hD_eq]
    exact ⟨hinside.1.le, hinside.2.le⟩
  obtain ⟨C, hC⟩ := UniformTrials.bound hp.toIsDiffusion
    (τ := fun w => firstHitTimePair (c : EReal) (e : EReal) w.1)
    (HitEvents.hit_pair (c : EReal) (e : EReal)) hs
    ⟨r + t, d, hdpos, by rintro x ⟨y, hy, rfl⟩; exact hkey y hy⟩
  have hmeanP : ∫⁻ w, timeToENNReal (firstHitTimePair (c : EReal) (e : EReal) w.1) ∂P (x0 : EReal) ≤ C :=
    hC (x0 : EReal) ⟨x0, ⟨hcx0.le, hx0_lt_e.le⟩, rfl⟩
  have hmeanP_fin : ∫⁻ w, timeToENNReal (firstHitTimePair (c : EReal) (e : EReal) w.1) ∂P (x0 : EReal) < ∞ :=
    hmeanP.trans_lt ENNReal.coe_lt_top
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hx0_cl : x0 ∈ closure I := subset_closure (interior_subset hx0_int)
  have hlaw_eq := lintegral_exit_changed_eq (P := P) (I := I) (ν := ν) hν hbase hw hx0_cl
    (a := (c : EReal)) (b := (e : EReal))
  have hpot := ExitPotential.potential hbase hw
    (a := (c : EReal)) (b := (e : EReal))
    (EReal.coe_le_coe_iff.2 hcx0.le) (EReal.coe_le_coe_iff.2 hx0_lt_e.le)
    (hc := by
      intro y hy hmem
      have hy_cl : y ∈ closure I := hSsub hy
      have hc_mem : (c : EReal) ∈ Set.Ioo a b := by
        rw [← himg]
        exact ⟨c, hc_int, rfl⟩
      have hcy : (c : EReal) < (y : EReal) := hmem.1
      have hye : (y : EReal) < (e : EReal) := hmem.2
      have hye_b : (y : EReal) < b := by rwa [← hb]
      have hy_int : ((y : EReal) ∈ ((↑) '' interior I : Set EReal)) := by
        rw [himg]
        exact ⟨hc_mem.1.trans hcy, hye_b⟩
      obtain ⟨z, hz, hzy⟩ := hy_int
      have hzy' : z = y := EReal.coe_injective hzy
      exact Set.disjoint_left.1 hdisj (hzy' ▸ hz) hy)
    (hd := by
      intro y hy
      rcases hy with h | h
      · have hy' : y = c := EReal.coe_injective h
        rw [hy']
        exact subset_closure (interior_subset hc_int)
      · have hy' : y = e := EReal.coe_injective h
        rw [hy']
        exact he.1)
    (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_congr fun w => setLIntegral_one_lt_exit _] at hpot
  simp only [mul_one] at hpot
  have hW_fin : ∫⁻ w, timeToENNReal
      (firstHitTimePair (c : EReal) (e : EReal) (TraceContinuity.changed ν w).1) ∂W x0 < ∞ := by
    rw [← hlaw_eq]
    exact hmeanP_fin
  have hgreen_fin : ∫⁻ y, intervalGreenFunction (c : EReal) (e : EReal) x0 y ∂ν < ∞ := by
    rw [← hpot]
    exact hW_fin
  exact exists_nhds_lintegral_enorm_lt_top_of_green_finite_right hcx0 hx0_lt_e hν_Ioi hgreen_fin

/-- A finite Green integral on `(e, c)` yields a neighbourhood of the left endpoint `e` with finite
first moment. -/
private lemma exists_nhds_lintegral_enorm_lt_top_of_green_finite_left {e x0 c : ℝ}
    (hex0 : e < x0) (hx0c : x0 < c) (hν_Iio : ν (Set.Iio e) = 0)
    (hgreen : ∫⁻ y, intervalGreenFunction (e : EReal) (c : EReal) x0 y ∂ν < ∞) :
    ∃ U ∈ 𝓝 e, ∫⁻ y in U, ‖y - e‖ₑ ∂ν < ∞ := by
  have hdiff : 0 < c - e := sub_pos.2 (lt_trans hex0 hx0c)
  set κ : ℝ := 2 * (c - x0) / (c - e) with hκdef
  have hκpos : 0 < κ := by
    rw [hκdef]
    positivity
  let U : Set ℝ := Set.Ioo (e - 1) x0
  have hU_nhds : U ∈ 𝓝 e := Ioo_mem_nhds (by linarith : e - 1 < e) hex0
  have hν_e1 : ν (Set.Ioo (e - 1) e) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hν_Iio
    exact hy.2
  have hae_eq : ∀ᵐ y ∂ν, U.indicator (fun y : ℝ => ‖y - e‖ₑ) y =
      (Set.Ioo e x0).indicator (fun y : ℝ => ‖y - e‖ₑ) y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν_e1] with y hy
    by_cases hUIoo : y ∈ Set.Ioo e x0
    · have hU : y ∈ U := ⟨by linarith [hUIoo.1], hUIoo.2⟩
      rw [Set.indicator_of_mem hU, Set.indicator_of_mem hUIoo]
    · have hUind : U.indicator (fun y : ℝ => ‖y - e‖ₑ) y = 0 := by
        by_cases hyU : y ∈ U
        · rw [Set.indicator_of_mem hyU]
          have hyle : y ≤ e := le_of_not_gt (fun hlt => hUIoo ⟨hlt, hyU.2⟩)
          have hyeq : y = e := by
            by_contra hne
            exact hy ⟨hyU.1, lt_of_le_of_ne hyle hne⟩
          simp [hyeq]
        · rw [Set.indicator_of_notMem hyU]
      rw [hUind, Set.indicator_of_notMem hUIoo]
  have hUeq : ∫⁻ y in U, ‖y - e‖ₑ ∂ν = ∫⁻ y in Set.Ioo e x0, ‖y - e‖ₑ ∂ν := by
    rw [← lintegral_indicator measurableSet_Ioo (μ := ν) (s := U) (f := fun y : ℝ => ‖y - e‖ₑ)]
    rw [← lintegral_indicator measurableSet_Ioo (μ := ν) (s := Set.Ioo e x0) (f := fun y : ℝ => ‖y - e‖ₑ)]
    exact lintegral_congr_ae hae_eq
  have hpt : ∀ y ∈ Set.Ioo e x0,
      ‖y - e‖ₑ = (ENNReal.ofReal κ)⁻¹ * intervalGreenFunction (e : EReal) (c : EReal) x0 y := by
    intro y hy
    have hey : e < y := hy.1
    have hyx : y < x0 := hy.2
    have hg : intervalGreenFunction (e : EReal) (c : EReal) x0 y =
        ENNReal.ofReal (κ * (y - e)) := by
      simp only [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot e), ite_eq_right (EReal.coe_ne_top c),
        EReal.toReal_coe, min_eq_right hy.2.le, max_eq_left hy.2.le]
      congr 1
      rw [hκdef]
      field_simp [ne_of_gt hdiff]
    rw [hg, ENNReal.ofReal_mul (le_of_lt hκpos), ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 hκpos) ENNReal.ofReal_ne_top, one_mul,
      Real.enorm_eq_ofReal_abs, abs_of_pos (by linarith : 0 < y - e)]
  have hIoo_eq : ∫⁻ y in Set.Ioo e x0, ‖y - e‖ₑ ∂ν =
      (ENNReal.ofReal κ)⁻¹ * ∫⁻ y in Set.Ioo e x0,
        intervalGreenFunction (e : EReal) (c : EReal) x0 y ∂ν := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
    have hr : (ENNReal.ofReal κ)⁻¹ ≠ ∞ :=
      (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hκpos)).ne
    exact lintegral_const_mul' _ _ hr
  refine ⟨U, hU_nhds, ?_⟩
  rw [hUeq, hIoo_eq]
  have hmono : ∫⁻ y in Set.Ioo e x0, intervalGreenFunction (e : EReal) (c : EReal) x0 y ∂ν ≤
      ∫⁻ y, intervalGreenFunction (e : EReal) (c : EReal) x0 y ∂ν := by
    simpa using lintegral_mono_set (Set.subset_univ (Set.Ioo e x0))
  have hκ_inv_lt : (ENNReal.ofReal κ)⁻¹ < ∞ :=
    ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hκpos)
  exact (mul_le_mul_of_nonneg_left hmono zero_le).trans_lt (ENNReal.mul_lt_top hκ_inv_lt hgreen)

/-- A finite left endpoint which is accessible has a finite first moment for the speed measure in
some neighbourhood. -/
private lemma moment_of_accessible_left (hp : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a b : EReal}
    (hclR : closure I = {x : ℝ | (x : EReal) ∈ Set.Icc a b})
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (he : e ∈ closure I \ interior I) (ha : (e : EReal) = a)
    (hacc : IsAccessiblePoint I P e) :
    ∃ U ∈ 𝓝 e, (∫⁻ y in U, ‖y - e‖ₑ ∂ν) < ∞ := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hSsub : ν.singularitySet ⊆ closure I := (SpeedSupport.facts hbase).2.2.2.1
  have hdisj : Disjoint (interior I) ν.singularitySet := (SpeedSupport.facts hbase).2.2.1
  have hcl : closure I ⊆ Set.Ici e := closure_subset_Ici_of_left_endpoint hclR ha
  have hν_Iio : ν (Set.Iio e) = 0 := by
    refine measure_mono_null (fun y hy => ?_) hν.measure_compl_closure
    intro hmem
    exact not_le_of_gt hy (hcl hmem)
  obtain ⟨x0, hx0_int, hx0_acc⟩ := hacc
  have he_lt_x0 : e < x0 := interior_subset_Ioi_of_left_endpoint himg ha hx0_int
  obtain ⟨t, ht0⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hx0_acc
  obtain ⟨c, hc_int, hx0c⟩ := exists_interior_gt_of_mem_interior himg hx0_int
  have hreg : P (c : EReal) {w | firstHitTime (x0 : EReal) w.1 < ⊤} ≠ 0 :=
    hp.measure_firstHitTime_ne_zero c hc_int x0 (interior_subset hx0_int)
  obtain ⟨r, hr0⟩ := BoundedExit.exists_measure_firstHitTime_le_ne_zero hreg
  set δ : ℝ≥0∞ := P (x0 : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} with hδdef
  set δ' : ℝ≥0∞ := P (c : EReal) {w | firstHitTime (x0 : EReal) w.1 ≤ (r : WithTop ℝ≥0)} with hδ'def
  have hδpos : 0 < δ := pos_iff_ne_zero.2 ht0
  have hδ'pos : 0 < δ' := pos_iff_ne_zero.2 hr0
  set d : ℝ≥0∞ := min δ (δ * δ') with hddef
  have hdpos : 0 < d := lt_min hδpos (ENNReal.mul_pos ht0 hr0)
  have hkey : ∀ y ∈ Set.Icc e c, d ≤ P (y : EReal)
      {w | firstHitTimePair (e : EReal) (c : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
    intro y hy
    rcases le_total y x0 with hyx0 | hx0y
    · -- y ∈ [e, x0]: pass from x0 toward e
      have hyu : (y : EReal) ∈ Set.uIcc (x0 : EReal) (e : EReal) := by
        rw [Set.uIcc_of_ge (EReal.coe_le_coe_iff.2 he_lt_x0.le), Set.mem_Icc]
        exact ⟨EReal.coe_le_coe_iff.2 hy.1, EReal.coe_le_coe_iff.2 hyx0⟩
      have hpass := UniformTrials.pass hp.toIsDiffusion hyu t
      have hδy : δ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} := hpass
      calc d ≤ δ := min_le_left δ (δ * δ')
        _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} := hδy
        _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
            refine measure_mono (fun w hw => ?_)
            exact hw.trans (WithTop.coe_le_coe.2 (le_add_of_nonneg_left (bot_le : (0 : ℝ≥0) ≤ r)))
        _ ≤ P (y : EReal) {w | firstHitTimePair (e : EReal) (c : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
            refine measure_mono (fun w hw => ?_)
            change firstHitTimePair (e : EReal) (c : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)
            exact (min_le_left _ _).trans hw
    · -- y ∈ [x0, c]: pass from c toward x0, then hit e from x0
      have hyu : (y : EReal) ∈ Set.uIcc (c : EReal) (x0 : EReal) := by
        rw [Set.uIcc_of_ge (EReal.coe_le_coe_iff.2 hx0c.le), Set.mem_Icc]
        exact ⟨EReal.coe_le_coe_iff.2 hx0y, EReal.coe_le_coe_iff.2 hy.2⟩
      have hpass := UniformTrials.pass hp.toIsDiffusion hyu r
      have h2 := measure_firstHitTime_le_add hp.toIsDiffusion (y : EReal) (x0 : EReal) (e : EReal) r t
      have hmul : δ * δ' ≤ P (y : EReal)
          {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
        calc δ * δ' = δ' * δ := mul_comm δ δ'
          _ ≤ P (y : EReal) {w | firstHitTime (x0 : EReal) w.1 ≤ (r : WithTop ℝ≥0)} * δ :=
              mul_le_mul_left hpass δ
          _ = P (y : EReal) {w | firstHitTime (x0 : EReal) w.1 ≤ (r : WithTop ℝ≥0)} *
              P (x0 : EReal) {w | firstHitTime (e : EReal) w.1 ≤ (t : WithTop ℝ≥0)} := by
              rw [hδdef]
          _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := h2
      calc d ≤ δ * δ' := min_le_right δ (δ * δ')
        _ ≤ P (y : EReal) {w | firstHitTime (e : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := hmul
        _ ≤ P (y : EReal) {w | firstHitTimePair (e : EReal) (c : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)} := by
            refine measure_mono (fun w hw => ?_)
            change firstHitTimePair (e : EReal) (c : EReal) w.1 ≤ ((r + t : ℝ≥0) : WithTop ℝ≥0)
            exact (min_le_left _ _).trans hw
  let D : Set EReal := (↑) '' Set.Icc e c
  have hD_eq : D = Set.Icc (e : EReal) (c : EReal) := by
    change (↑) '' Set.Icc e c = Set.Icc (e : EReal) (c : EReal)
    rw [EReal.image_coe_Icc]
  have hs : ∀ x ∈ D, ∀ᵐ w ∂P x, ∀ t0 : ℝ≥0, (t0 : WithTop ℝ≥0) <
      firstHitTimePair (e : EReal) (c : EReal) w.1 →
      w.1 t0 ∈ D ∧ firstHitTimePair (e : EReal) (c : EReal) w.1 =
        t0 + firstHitTimePair (e : EReal) (c : EReal) (w.shift t0).1 := by
    rintro x ⟨y, hy, rfl⟩
    filter_upwards [hp.ae_eval_zero (y : EReal)] with w hw t0 ht0
    have hw0 : w.1 0 ∈ Set.Icc (e : EReal) (c : EReal) := by
      rw [hw]
      exact ⟨EReal.coe_le_coe_iff.2 hy.1, EReal.coe_le_coe_iff.2 hy.2⟩
    have hinside := HitEvents.inside w hw0 ht0
    refine ⟨?_, HitEvents.residual_pair w (e : EReal) (c : EReal) t0 ht0.le⟩
    rw [hD_eq]
    exact ⟨hinside.1.le, hinside.2.le⟩
  obtain ⟨C, hC⟩ := UniformTrials.bound hp.toIsDiffusion
    (τ := fun w => firstHitTimePair (e : EReal) (c : EReal) w.1)
    (HitEvents.hit_pair (e : EReal) (c : EReal)) hs
    ⟨r + t, d, hdpos, by rintro x ⟨y, hy, rfl⟩; exact hkey y hy⟩
  have hmeanP : ∫⁻ w, timeToENNReal (firstHitTimePair (e : EReal) (c : EReal) w.1) ∂P (x0 : EReal) ≤ C :=
    hC (x0 : EReal) ⟨x0, ⟨he_lt_x0.le, hx0c.le⟩, rfl⟩
  have hmeanP_fin : ∫⁻ w, timeToENNReal (firstHitTimePair (e : EReal) (c : EReal) w.1) ∂P (x0 : EReal) < ∞ :=
    hmeanP.trans_lt ENNReal.coe_lt_top
  obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
  have hx0_cl : x0 ∈ closure I := subset_closure (interior_subset hx0_int)
  have hlaw_eq := lintegral_exit_changed_eq (P := P) (I := I) (ν := ν) hν hbase hw hx0_cl
    (a := (e : EReal)) (b := (c : EReal))
  have hpot := ExitPotential.potential hbase hw
    (a := (e : EReal)) (b := (c : EReal))
    (EReal.coe_le_coe_iff.2 he_lt_x0.le) (EReal.coe_le_coe_iff.2 hx0c.le)
    (hc := by
      intro y hy hmem
      have hy_cl : y ∈ closure I := hSsub hy
      have hc_mem : (c : EReal) ∈ Set.Ioo a b := by
        rw [← himg]
        exact ⟨c, hc_int, rfl⟩
      have hey : (e : EReal) < (y : EReal) := hmem.1
      have hyc : (y : EReal) < (c : EReal) := hmem.2
      have ha_y : a < (y : EReal) := by
        rw [← ha]
        exact hey
      have hy_int : ((y : EReal) ∈ ((↑) '' interior I : Set EReal)) := by
        rw [himg]
        exact ⟨ha_y, hyc.trans hc_mem.2⟩
      obtain ⟨z, hz, hzy⟩ := hy_int
      have hzy' : z = y := EReal.coe_injective hzy
      exact Set.disjoint_left.1 hdisj (hzy' ▸ hz) hy)
    (hd := by
      intro y hy
      rcases hy with h | h
      · have hy' : y = e := EReal.coe_injective h
        rw [hy']
        exact he.1
      · have hy' : y = c := EReal.coe_injective h
        rw [hy']
        exact subset_closure (interior_subset hc_int))
    (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
  rw [lintegral_congr fun w => setLIntegral_one_lt_exit _] at hpot
  simp only [mul_one] at hpot
  have hW_fin : ∫⁻ w, timeToENNReal
      (firstHitTimePair (e : EReal) (c : EReal) (TraceContinuity.changed ν w).1) ∂W x0 < ∞ := by
    rw [← hlaw_eq]
    exact hmeanP_fin
  have hgreen_fin : ∫⁻ y, intervalGreenFunction (e : EReal) (c : EReal) x0 y ∂ν < ∞ := by
    rw [← hpot]
    exact hW_fin
  exact exists_nhds_lintegral_enorm_lt_top_of_green_finite_left he_lt_x0 hx0c hν_Iio hgreen_fin

/-- A finite first moment at the right endpoint `e` implies that the endpoint is accessible. -/
private lemma accessible_of_moment_right (hp : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a b : EReal} (hab : a < b)
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (he : e ∈ closure I \ interior I) (hb : (e : EReal) = b)
    (hmom : ∃ U ∈ 𝓝 e, (∫⁻ y in U, ‖y - e‖ₑ ∂ν) < ∞) :
    IsAccessiblePoint I P e := by
  have := hp.isMarkovKernel
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hSsub : ν.singularitySet ⊆ closure I := (SpeedSupport.facts hbase).2.2.2.1
  have hdisj : Disjoint (interior I) ν.singularitySet := (SpeedSupport.facts hbase).2.2.1
  obtain ⟨U, hU, hUfin⟩ := hmom
  obtain ⟨tU, htU, htopen, het⟩ := mem_nhds_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 htopen e het
  have hIooU : Set.Ioo (e - ε) (e + ε) ⊆ U := by
    intro x hx
    have hxb : x ∈ Metric.ball e ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact htU (hball hxb)
  obtain ⟨c, hc_int, hce_eps, hce⟩ := exists_interior_lt_of_right_endpoint hab himg hb hε
  have hsubU : Set.Icc c e ⊆ U := by
    intro y hy
    exact hIooU ⟨by linarith [hy.1], by linarith [hy.2]⟩
  set x : ℝ := (c + e) / 2 with hxdef
  have hcx : c < x := by rw [hxdef]; linarith
  have hxe : x < e := by rw [hxdef]; linarith
  have hx_int : x ∈ interior I := by
    have hc_mem : (c : EReal) ∈ Set.Ioo a b := by
      rw [← himg]; exact ⟨c, hc_int, rfl⟩
    have hx_mem : (x : EReal) ∈ Set.Ioo a b := by
      refine ⟨hc_mem.1.trans (EReal.coe_lt_coe_iff.2 hcx), ?_⟩
      rw [← hb]
      exact EReal.coe_lt_coe_iff.2 hxe
    have hmem : (x : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [himg]
    obtain ⟨z, hz, hzx⟩ := hmem
    have hzx' : z = x := EReal.coe_injective hzx
    rwa [hzx'] at hz
  have hc_mem_ab : (c : EReal) ∈ Set.Ioo a b := by
    rw [← himg]; exact ⟨c, hc_int, rfl⟩
  have hx_mem_ab : (x : EReal) ∈ Set.Ioo a b := by
    rw [← himg]; exact ⟨x, hx_int, rfl⟩
  have hc_sub : Set.Icc c x ⊆ interior I := by
    intro y hy
    have hay : a < (y : EReal) := hc_mem_ab.1.trans_le (EReal.coe_le_coe_iff.2 hy.1)
    have hyb : (y : EReal) < b := (EReal.coe_le_coe_iff.2 hy.2).trans_lt hx_mem_ab.2
    have hmem : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      exact ⟨hay, hyb⟩
    obtain ⟨z, hz, hzy⟩ := hmem
    have hzy' : z = y := EReal.coe_injective hzy
    rwa [hzy'] at hz
  -- finiteness of the Green integral on `(c, e)` from the first moment near `e`
  set κ : ℝ := 2 * (x - c) / (e - c) with hκdef
  have hdiff : 0 < e - c := sub_pos.2 (lt_trans hcx hxe)
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  have hgreen_fin : ∫⁻ y, intervalGreenFunction (c : EReal) (e : EReal) x y ∂ν < ∞ := by
    set g : ℝ → ℝ≥0∞ := fun y => intervalGreenFunction (c : EReal) (e : EReal) x y with hgdef
    have hg_eq : ∀ y : ℝ, g y = ENNReal.ofReal (2 * (min x y - c) * (e - max x y) / (e - c)) := by
      intro y
      dsimp only [g]
      simp only [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot c), ite_eq_right (EReal.coe_ne_top e),
        EReal.toReal_coe]
    have hg_zero_left : ∀ y < c, g y = 0 := by
      intro y hy
      have hyx : y ≤ x := le_of_lt (lt_trans hy hcx)
      rw [hg_eq, min_eq_right hyx, max_eq_left hyx, ENNReal.ofReal_eq_zero.2]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (le_of_lt hdiff)
    have hg_zero_right : ∀ y, e < y → g y = 0 := by
      intro y hy
      have hxy : x ≤ y := le_of_lt (lt_trans hxe hy)
      rw [hg_eq, min_eq_left hxy, max_eq_right hxy, ENNReal.ofReal_eq_zero.2]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (le_of_lt hdiff)
    have hg_zero_out : ∀ y, y < c ∨ e < y → g y = 0 := by
      intro y hy
      rcases hy with hy | hy
      · exact hg_zero_left y hy
      · exact hg_zero_right y hy
    have hg_ind : g = (Set.Icc c e).indicator g := by
      funext y
      by_cases hy : y ∈ Set.Icc c e
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have h0 : g y = 0 := by
          by_cases hyc : y < c
          · exact hg_zero_left y hyc
          · have hcy : c ≤ y := le_of_not_gt hyc
            have hye : e < y := by
              by_contra hle
              exact hy ⟨hcy, le_of_not_gt hle⟩
            exact hg_zero_right y hye
        exact h0
    have hg_Icc_cx : ∀ y ∈ Set.Icc c x, g y ≤ ENNReal.ofReal (2 * (e - x)) := by
      intro y hy
      have hyx : y ≤ x := hy.2
      rw [hg_eq, min_eq_right hyx, max_eq_left hyx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfrac : 2 * (y - c) * (e - x) / (e - c) ≤ 2 * (x - c) * (e - x) / (e - c) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hdiff)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by linarith)
      have hfrac2 : 2 * (x - c) * (e - x) / (e - c) ≤ 2 * (e - x) := by
        rw [div_le_iff₀ hdiff]
        nlinarith [sub_pos.2 hcx, sub_pos.2 hxe]
      linarith
    have hg_Ioc_xe : ∀ y ∈ Set.Ioc x e, g y = ENNReal.ofReal κ * ‖y - e‖ₑ := by
      intro y hy
      have hxy : x ≤ y := hy.1.le
      have hye : y ≤ e := hy.2
      have hgval : g y = ENNReal.ofReal (κ * (e - y)) := by
        rw [hg_eq, min_eq_left hxy, max_eq_right hxy]
        congr 1
        rw [hκdef]
        field_simp [ne_of_gt hdiff]
      rw [hgval, ENNReal.ofReal_mul (le_of_lt hκpos), Real.enorm_eq_ofReal_abs,
        abs_of_nonpos (by linarith : y - e ≤ 0), neg_sub]
    have hUnion : Set.Icc c e = Set.Icc c x ∪ Set.Ioc x e := by
      ext y
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : y ≤ x
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨lt_of_not_ge h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hxe.le⟩
        · exact ⟨hcx.le.trans h1.le, h2⟩
    have hdisj : Disjoint (Set.Icc c x) (Set.Ioc x e) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      exact not_lt_of_ge hy1.2 hy2.1
    have h1_le : ∫⁻ y in Set.Icc c x, g y ∂ν ≤ ENNReal.ofReal (2 * (e - x)) * ν (Set.Icc c x) := by
      rw [← lintegral_indicator measurableSet_Icc (f := g)]
      rw [← setLIntegral_const, ← lintegral_indicator measurableSet_Icc
        (f := fun _ : ℝ => ENNReal.ofReal (2 * (e - x)))]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Set.Icc c x
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        exact hg_Icc_cx y hy
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    have h2_eq : ∫⁻ y in Set.Ioc x e, g y ∂ν =
        ENNReal.ofReal κ * ∫⁻ y in Set.Ioc x e, ‖y - e‖ₑ ∂ν := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hg_Ioc_xe]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h2_le : ENNReal.ofReal κ * ∫⁻ y in Set.Ioc x e, ‖y - e‖ₑ ∂ν ≤
        ENNReal.ofReal κ * ∫⁻ y in U, ‖y - e‖ₑ ∂ν := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine lintegral_mono_set ?_
      intro y hy
      exact hsubU ⟨le_of_lt (lt_trans hcx hy.1), hy.2⟩
    have hν_Icc_cx : ν (Set.Icc c x) < ∞ :=
      SpeedSupport.finiteCompact hbase isCompact_Icc hc_sub
    rw [hg_ind, lintegral_indicator measurableSet_Icc, show (Set.Icc c e) = Set.Icc c x ∪ Set.Ioc x e from hUnion,
      lintegral_union measurableSet_Ioc hdisj, h2_eq]
    have h1_fin : ∫⁻ y in Set.Icc c x, g y ∂ν < ∞ :=
      h1_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_Icc_cx)
    have h2_fin : ENNReal.ofReal κ * ∫⁻ y in Set.Ioc x e, ‖y - e‖ₑ ∂ν < ∞ :=
      h2_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUfin)
    exact ENNReal.add_lt_top.2 ⟨h1_fin, h2_fin⟩
  -- finite mean exit time from `(c, e)` starting at `x`
  have hc_mem_I : c ∈ I := interior_subset hc_int
  have hx_cl : x ∈ closure I := subset_closure (interior_subset hx_int)
  have he_cl : e ∈ closure I := he.1
  have hc_cond : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (c : EReal) (e : EReal) := by
    intro y hy hmem
    have hcy : (c : EReal) < (y : EReal) := hmem.1
    have hye : (y : EReal) < (e : EReal) := hmem.2
    have hyb : (y : EReal) < b := by rwa [← hb]
    have hy_int : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      exact ⟨hc_mem_ab.1.trans hcy, hyb⟩
    obtain ⟨z, hz, hzy⟩ := hy_int
    have hzy' : z = y := EReal.coe_injective hzy
    exact Set.disjoint_left.1 hdisj (hzy' ▸ hz) hy
  have hd_cond : ∀ y : ℝ, (y : EReal) = (c : EReal) ∨ (y : EReal) = (e : EReal) → y ∈ closure I := by
    intro y hy
    rcases hy with h | h
    · have hy' : y = c := EReal.coe_injective h
      rw [hy']
      exact subset_closure hc_mem_I
    · have hy' : y = e := EReal.coe_injective h
      rw [hy']
      exact he_cl
  have hmean_eq : ∫⁻ ω, timeToENNReal (firstHitTimePair (c : EReal) (e : EReal) ω.1) ∂P (x : EReal) =
      ∫⁻ y, intervalGreenFunction (c : EReal) (e : EReal) x y ∂ν := by
    obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
    rw [lintegral_exit_changed_eq hν hbase hw hx_cl (a := (c : EReal)) (b := (e : EReal))]
    have hpot := ExitPotential.potential hbase hw
      (a := (c : EReal)) (b := (e : EReal))
      (EReal.coe_le_coe_iff.2 hcx.le) (EReal.coe_le_coe_iff.2 hxe.le) hc_cond hd_cond
      (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
    rw [lintegral_congr fun w => setLIntegral_one_lt_exit _] at hpot
    simpa only [mul_one] using hpot
  have hmean_fin : ∫⁻ ω, timeToENNReal (firstHitTimePair (c : EReal) (e : EReal) ω.1) ∂P (x : EReal) < ∞ := by
    rw [hmean_eq]
    exact hgreen_fin
  have hTfin : ∀ᵐ ω ∂P (x : EReal), firstHitTimePair (c : EReal) (e : EReal) ω.1 < ⊤ := by
    have hmeas : Measurable fun ω : ContinuousPath EReal =>
        timeToENNReal (firstHitTimePair (c : EReal) (e : EReal) ω.1) :=
      Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
        (fun t => (HitEvents.hit_pair (c : EReal) (e : EReal)).measurable' measurableSet_Ioi)
    filter_upwards [ae_lt_top hmeas hmean_fin.ne] with ω hω
    exact (timeToENNReal_lt_top_iff _).1 hω
  -- positive probability to hit `e` by the scale-function / monotone sequence argument
  let bseq : ℕ → ℝ := fun n => e - (e - x) / ((n : ℝ) + 2)
  have hb_lt_e : ∀ n, bseq n < e := by
    intro n
    dsimp only [bseq]
    have hpos : 0 < (e - x) / ((n : ℝ) + 2) := by positivity
    linarith
  have hx_lt_b : ∀ n, x < bseq n := by
    intro n
    dsimp only [bseq]
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : (e - x) / ((n : ℝ) + 2) < e - x := by
      rw [div_lt_iff₀ hden]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [sub_pos.2 hxe]
    linarith
  have hb_int : ∀ n, bseq n ∈ interior I := by
    intro n
    have hb_mem_ab : (bseq n : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      refine ⟨hx_mem_ab.1.trans (EReal.coe_lt_coe_iff.2 (hx_lt_b n)), ?_⟩
      rw [← hb]
      exact EReal.coe_lt_coe_iff.2 (hb_lt_e n)
    obtain ⟨z, hz, hzb⟩ := hb_mem_ab
    have hzb' : z = bseq n := EReal.coe_injective hzb
    rwa [hzb'] at hz
  have hcb : ∀ n, c < bseq n := fun n => lt_trans hcx (hx_lt_b n)
  have hb_mono : StrictMono bseq := by
    intro m n hmn
    dsimp only [bseq]
    apply sub_lt_sub_left
    have hmn' : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
    refine div_lt_div_of_pos_left (sub_pos.2 hxe) (by positivity) hmn'
  have hb_tendsto : Tendsto bseq atTop (𝓝 e) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr (fun n => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : Tendsto (fun n : ℕ => (e - x) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using h1.const_mul (e - x)
    have h3 : Tendsto (fun n : ℕ => e - (e - x) * (1 / ((n : ℝ) + 2))) atTop (𝓝 (e - 0)) :=
      tendsto_const_nhds.sub h2
    rw [sub_zero] at h3
    exact h3.congr (fun n => by dsimp only [bseq]; ring)
  have hscale : IsOnNaturalScale I P := isOnNaturalScale_of_isTimeChangeMeasure hp hν
  have hreal : ∀ n, (P (x : EReal)).real
      {w : ContinuousPath EReal | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} =
        (x - c) / (bseq n - c) := by
    intro n
    have h := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hscale (p := id)
      (ha := hc_mem_I) (hb := interior_subset (hb_int n)) (hab := lt_trans hcx (hx_lt_b n))
      (hx := ⟨hcx.le, (hx_lt_b n).le⟩)
    simpa using h
  let A : ℕ → Set (ContinuousPath EReal) := fun n =>
    {w | w.1 0 = (x : EReal)} ∩
      {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    (((measurable_pi_apply 0).comp measurable_subtype_coe) (measurableSet_singleton _)).inter
      (CrossingLaw.measurableSet_firstHitTime_lt _ _)
  have hA_anti : Antitone A := by
    intro m n hmn w hw
    rcases hw with ⟨h0, hhit⟩
    have hb_le : (bseq m : EReal) ≤ (bseq n : EReal) := EReal.coe_le_coe_iff.2 (hb_mono.monotone hmn)
    have hy : (bseq m : EReal) ∈ Set.uIcc (w.1 0) (bseq n : EReal) := by
      rw [h0, Set.mem_uIcc]
      exact Or.inl ⟨EReal.coe_le_coe_iff.2 (hx_lt_b m).le, hb_le⟩
    have hcross := HitEvents.cross w hy
    exact ⟨h0, hcross.trans_lt hhit⟩
  have hA_P_eq : ∀ n, P (x : EReal) (A n) =
      P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} := by
    intro n
    have hmeas0 : MeasurableSet {w : ContinuousPath EReal | w.1 0 = (x : EReal)} :=
      ((measurable_pi_apply 0).comp measurable_subtype_coe) (measurableSet_singleton _)
    have h0 : P (x : EReal) {w | w.1 0 = (x : EReal)}ᶜ = 0 :=
      (ae_iff).1 (hp.ae_eval_zero (x : EReal))
    have hSmeas := CrossingLaw.measurableSet_firstHitTime_lt (bseq n : EReal) (c : EReal)
    refine le_antisymm (measure_mono (fun w hw => hw.2)) ?_
    have hsub : {w : ContinuousPath EReal | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} ⊆
        A n ∪ {w | w.1 0 = (x : EReal)}ᶜ := by
      intro w hw
      by_cases hw0 : w.1 0 = (x : EReal)
      · exact Or.inl ⟨hw0, hw⟩
      · exact Or.inr hw0
    calc P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1}
        ≤ P (x : EReal) (A n ∪ {w | w.1 0 = (x : EReal)}ᶜ) := measure_mono hsub
      _ ≤ P (x : EReal) (A n) + P (x : EReal) {w | w.1 0 = (x : EReal)}ᶜ := measure_union_le _ _
      _ = P (x : EReal) (A n) := by rw [h0, add_zero]
  have hA_P : ∀ n, P (x : EReal) (A n) = ENNReal.ofReal ((x - c) / (bseq n - c)) := by
    intro n
    rw [hA_P_eq n]
    have hSmeas := CrossingLaw.measurableSet_firstHitTime_lt (bseq n : EReal) (c : EReal)
    have hfinS : P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} < ∞ :=
      measure_lt_top _ _
    calc P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1}
        = ENNReal.ofReal ((P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 <
            firstHitTime (c : EReal) w.1}).toReal) := (ENNReal.ofReal_toReal hfinS.ne).symm
      _ = ENNReal.ofReal ((P (x : EReal)).real {w | firstHitTime (bseq n : EReal) w.1 <
            firstHitTime (c : EReal) w.1}) := rfl
      _ = ENNReal.ofReal ((x - c) / (bseq n - c)) := by rw [hreal n]
  have hlim_real : Tendsto (fun n : ℕ => (x - c) / (bseq n - c)) atTop (𝓝 ((x - c) / (e - c))) := by
    refine Tendsto.div tendsto_const_nhds ?_ (ne_of_gt hdiff)
    exact hb_tendsto.sub_const c
  have hlim_A : Tendsto (fun n : ℕ => P (x : EReal) (A n)) atTop (𝓝 (ENNReal.ofReal ((x - c) / (e - c)))) := by
    have h := (ENNReal.continuous_ofReal.tendsto ((x - c) / (e - c))).comp hlim_real
    exact h.congr (fun n => (hA_P n).symm)
  have hInter : Tendsto (fun n : ℕ => P (x : EReal) (A n)) atTop (𝓝 (P (x : EReal) (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop (μ := P (x : EReal)) (fun n => (hA_meas n).nullMeasurableSet)
      hA_anti ⟨0, (measure_lt_top _ _).ne⟩
  have hInter_val : P (x : EReal) (⋂ n, A n) = ENNReal.ofReal ((x - c) / (e - c)) :=
    tendsto_nhds_unique hInter hlim_A
  have hInter_pos : 0 < P (x : EReal) (⋂ n, A n) := by
    rw [hInter_val]
    exact ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 hcx) hdiff)
  -- the intersection of the events forces hitting `e` when the exit time of `(c, e)` is finite
  have hInter_sub : (⋂ n, A n) ∩ {w | firstHitTimePair (c : EReal) (e : EReal) w.1 < ⊤} ⊆
      {w | firstHitTime (e : EReal) w.1 < ⊤} := by
    intro w hw
    rcases hw with ⟨hwInter, hTlt⟩
    have hwA : ∀ n, w.1 0 = (x : EReal) ∧
        firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1 :=
      fun n => Set.mem_iInter.1 hwInter n
    by_contra hE
    have hE_top : firstHitTime (e : EReal) w.1 = ⊤ := le_antisymm le_top (not_lt.1 hE)
    have hTc : firstHitTime (c : EReal) w.1 = firstHitTimePair (c : EReal) (e : EReal) w.1 := by
      rw [firstHitTimePair, hE_top, min_eq_left le_top]
    have hTc_lt : firstHitTime (c : EReal) w.1 < ⊤ := hTc ▸ hTlt
    let tn : ℕ → ℝ≥0 := fun n => (firstHitTime (bseq n : EReal) w.1).untopD 0
    have hfin_n : ∀ n, firstHitTime (bseq n : EReal) w.1 < ⊤ :=
      fun n => lt_trans (hwA n).2 hTc_lt
    have htn_eq : ∀ n, firstHitTime (bseq n : EReal) w.1 = (tn n : WithTop ℝ≥0) := by
      intro n
      dsimp only [tn]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (hfin_n n))
      have hr' : firstHitTime (bseq n : EReal) w.1 = (r : WithTop ℝ≥0) := hr.symm
      rw [hr', WithTop.untopD_coe]
    have hwval_n : ∀ n, w.1 (tn n) = (bseq n : EReal) := by
      intro n
      exact ((firstHitTime_eq_coe_iff w.2 (bseq n : EReal) (tn n)).1 (htn_eq n)).1
    have htn_mono : Monotone tn := by
      intro m n hmn
      have hb_le : (bseq m : EReal) ≤ (bseq n : EReal) := EReal.coe_le_coe_iff.2 (hb_mono.monotone hmn)
      have hy : (bseq m : EReal) ∈ Set.uIcc (w.1 0) (bseq n : EReal) := by
        rw [(hwA m).1, Set.mem_uIcc]
        exact Or.inl ⟨EReal.coe_le_coe_iff.2 (hx_lt_b m).le, hb_le⟩
      have hcross := HitEvents.cross w hy
      have hcross' : ((tn m : WithTop ℝ≥0) ≤ (tn n : WithTop ℝ≥0)) := by
        rwa [← htn_eq m, ← htn_eq n]
      exact WithTop.coe_le_coe.1 hcross' 
    have htc_fin : firstHitTime (c : EReal) w.1 ≠ ⊤ := ne_top_of_lt hTc_lt
    obtain ⟨rc, hrc⟩ := WithTop.ne_top_iff_exists.1 htc_fin
    have hrc' : firstHitTime (c : EReal) w.1 = (rc : WithTop ℝ≥0) := hrc.symm
    have htn_bdd : ∀ n, tn n ≤ rc := by
      intro n
      dsimp only [tn]
      have hlt : firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1 := (hwA n).2
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (hfin_n n))
      have hr' : firstHitTime (bseq n : EReal) w.1 = (r : WithTop ℝ≥0) := hr.symm
      rw [hr', hrc'] at hlt
      rw [hr', WithTop.untopD_coe]
      exact WithTop.coe_le_coe.1 hlt.le
    let tstar : ℝ≥0 := ⨆ n, tn n
    have hbdd : BddAbove (Set.range tn) :=
      ⟨rc, by rintro y ⟨n, rfl⟩; exact htn_bdd n⟩
    have hstar_le : tstar ≤ rc := by
      change (⨆ n, tn n) ≤ rc
      exact ciSup_le htn_bdd
    have htn_tendsto : Tendsto tn atTop (𝓝 tstar) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · change a < ⨆ n, tn n at ha
        obtain ⟨n, hn⟩ := (lt_ciSup_iff hbdd).1 ha
        exact eventually_atTop.2 ⟨n, fun m hm => lt_of_lt_of_le hn (htn_mono hm)⟩
      · refine Eventually.of_forall fun n => ?_
        have h1 : tn n ≤ tstar := by
          change tn n ≤ ⨆ k, tn k
          exact le_ciSup hbdd n
        exact lt_of_le_of_lt h1 hb
    have hlim1 : Tendsto (fun n : ℕ => w.1 (tn n)) atTop (𝓝 (w.1 tstar)) :=
      (w.2.tendsto tstar).comp htn_tendsto
    have hlim2 : Tendsto (fun n : ℕ => w.1 (tn n)) atTop (𝓝 (e : EReal)) := by
      have h := (continuous_coe_real_ereal.tendsto e).comp hb_tendsto
      exact h.congr (fun n => (hwval_n n).symm)
    have hwstar : w.1 tstar = (e : EReal) := tendsto_nhds_unique hlim1 hlim2
    have hE_le : firstHitTime (e : EReal) w.1 ≤ (tstar : WithTop ℝ≥0) := by
      unfold firstHitTime
      have htmem : (tstar : WithTop ℝ≥0) ∈ (fun q : ℝ≥0 ↦ (q : WithTop ℝ≥0)) '' {q | w.1 q = (e : EReal)} :=
        ⟨tstar, hwstar, rfl⟩
      exact sInf_le htmem
    exact absurd (hE_top ▸ hE_le.trans_lt (WithTop.coe_lt_top tstar)) (lt_irrefl ⊤)
  have hT0 : P (x : EReal) {w | firstHitTimePair (c : EReal) (e : EReal) w.1 < ⊤}ᶜ = 0 :=
    (ae_iff).1 hTfin
  have hHit_pos : 0 < P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} := by
    have hsub : (⋂ n, A n) ⊆ {w | firstHitTime (e : EReal) w.1 < ⊤} ∪
        {w | firstHitTimePair (c : EReal) (e : EReal) w.1 < ⊤}ᶜ := by
      intro w hw
      by_cases hT : firstHitTimePair (c : EReal) (e : EReal) w.1 < ⊤
      · exact Or.inl (hInter_sub ⟨hw, hT⟩)
      · exact Or.inr hT
    have hle : P (x : EReal) (⋂ n, A n) ≤ P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} := by
      calc P (x : EReal) (⋂ n, A n)
          ≤ P (x : EReal) ({w | firstHitTime (e : EReal) w.1 < ⊤} ∪
              {w | firstHitTimePair (c : EReal) (e : EReal) w.1 < ⊤}ᶜ) := measure_mono hsub
        _ ≤ P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} +
            P (x : EReal) {w | firstHitTimePair (c : EReal) (e : EReal) w.1 < ⊤}ᶜ := measure_union_le _ _
        _ = P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} := by rw [hT0, add_zero]
    exact hInter_pos.trans_le hle
  exact ⟨x, hx_int, hHit_pos.ne'⟩

/-- A finite first moment at the left endpoint `e` implies that the endpoint is accessible. -/
private lemma accessible_of_moment_left (hp : IsRegularDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {a b : EReal} (hab : a < b)
    (himg : ((↑) '' interior I : Set EReal) = Set.Ioo a b)
    (he : e ∈ closure I \ interior I) (ha : (e : EReal) = a)
    (hmom : ∃ U ∈ 𝓝 e, (∫⁻ y in U, ‖y - e‖ₑ ∂ν) < ∞) :
    IsAccessiblePoint I P e := by
  have := hp.isMarkovKernel
  have hbase : SpeedSupport.Base I ν :=
    ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hSsub : ν.singularitySet ⊆ closure I := (SpeedSupport.facts hbase).2.2.2.1
  have hdisj : Disjoint (interior I) ν.singularitySet := (SpeedSupport.facts hbase).2.2.1
  obtain ⟨U, hU, hUfin⟩ := hmom
  obtain ⟨tU, htU, htopen, het⟩ := mem_nhds_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 htopen e het
  have hIooU : Set.Ioo (e - ε) (e + ε) ⊆ U := by
    intro x hx
    have hxb : x ∈ Metric.ball e ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact htU (hball hxb)
  obtain ⟨c, hc_int, hec, hce_eps⟩ := exists_interior_gt_of_left_endpoint hab himg ha hε
  have hsubU : Set.Icc e c ⊆ U := by
    intro y hy
    exact hIooU ⟨by linarith [hy.1], by linarith [hy.2]⟩
  set x : ℝ := (e + c) / 2 with hxdef
  have hex : e < x := by rw [hxdef]; linarith
  have hxc : x < c := by rw [hxdef]; linarith
  have hx_int : x ∈ interior I := by
    have hc_mem : (c : EReal) ∈ Set.Ioo a b := by
      rw [← himg]; exact ⟨c, hc_int, rfl⟩
    have hx_mem : (x : EReal) ∈ Set.Ioo a b := by
      refine ⟨?_, (EReal.coe_lt_coe_iff.2 hxc).trans hc_mem.2⟩
      rw [← ha]
      exact EReal.coe_lt_coe_iff.2 hex
    have hmem : (x : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [himg]
    obtain ⟨z, hz, hzx⟩ := hmem
    have hzx' : z = x := EReal.coe_injective hzx
    rwa [hzx'] at hz
  have hc_mem_ab : (c : EReal) ∈ Set.Ioo a b := by
    rw [← himg]; exact ⟨c, hc_int, rfl⟩
  have hx_mem_ab : (x : EReal) ∈ Set.Ioo a b := by
    rw [← himg]; exact ⟨x, hx_int, rfl⟩
  have hc_sub : Set.Icc x c ⊆ interior I := by
    intro y hy
    have hay : a < (y : EReal) := hx_mem_ab.1.trans_le (EReal.coe_le_coe_iff.2 hy.1)
    have hyb : (y : EReal) < b := (EReal.coe_le_coe_iff.2 hy.2).trans_lt hc_mem_ab.2
    have hmem : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      exact ⟨hay, hyb⟩
    obtain ⟨z, hz, hzy⟩ := hmem
    have hzy' : z = y := EReal.coe_injective hzy
    rwa [hzy'] at hz
  set κ : ℝ := 2 * (c - x) / (c - e) with hκdef
  have hdiff : 0 < c - e := sub_pos.2 (lt_trans hex hxc)
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  have hgreen_fin : ∫⁻ y, intervalGreenFunction (e : EReal) (c : EReal) x y ∂ν < ∞ := by
    set g : ℝ → ℝ≥0∞ := fun y => intervalGreenFunction (e : EReal) (c : EReal) x y with hgdef
    have hg_eq : ∀ y : ℝ, g y = ENNReal.ofReal (2 * (min x y - e) * (c - max x y) / (c - e)) := by
      intro y
      dsimp only [g]
      simp only [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot e), ite_eq_right (EReal.coe_ne_top c),
        EReal.toReal_coe]
    have hg_zero_left : ∀ y < e, g y = 0 := by
      intro y hy
      have hyx : y ≤ x := le_of_lt (lt_trans hy hex)
      rw [hg_eq, min_eq_right hyx, max_eq_left hyx, ENNReal.ofReal_eq_zero.2]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (le_of_lt hdiff)
    have hg_zero_right : ∀ y, c < y → g y = 0 := by
      intro y hy
      have hxy : x ≤ y := le_of_lt (lt_trans hxc hy)
      rw [hg_eq, min_eq_left hxy, max_eq_right hxy, ENNReal.ofReal_eq_zero.2]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (le_of_lt hdiff)
    have hg_ind : g = (Set.Icc e c).indicator g := by
      funext y
      by_cases hy : y ∈ Set.Icc e c
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have h0 : g y = 0 := by
          by_cases hye : y < e
          · exact hg_zero_left y hye
          · have hey : e ≤ y := le_of_not_gt hye
            have hyc : c < y := by
              by_contra hle
              exact hy ⟨hey, le_of_not_gt hle⟩
            exact hg_zero_right y hyc
        exact h0
    have hg_Ico_ex : ∀ y ∈ Set.Ico e x, g y = ENNReal.ofReal κ * ‖y - e‖ₑ := by
      intro y hy
      have hey : e ≤ y := hy.1
      have hyx : y ≤ x := hy.2.le
      have hgval : g y = ENNReal.ofReal (κ * (y - e)) := by
        rw [hg_eq, min_eq_right hyx, max_eq_left hyx]
        congr 1
        rw [hκdef]
        field_simp [ne_of_gt hdiff]
      rw [hgval, ENNReal.ofReal_mul (le_of_lt hκpos), Real.enorm_eq_ofReal_abs,
        abs_of_nonneg (by linarith : 0 ≤ y - e)]
    have hg_Icc_xc : ∀ y ∈ Set.Icc x c, g y ≤ ENNReal.ofReal (2 * (x - e)) := by
      intro y hy
      have hxy : x ≤ y := hy.1
      rw [hg_eq, min_eq_left hxy, max_eq_right hxy]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfrac : 2 * (x - e) * (c - y) / (c - e) ≤ 2 * (x - e) := by
        rw [div_le_iff₀ hdiff]
        nlinarith [sub_pos.2 hex, sub_pos.2 hxc]
      nlinarith
    have hUnion : Set.Icc e c = Set.Ico e x ∪ Set.Icc x c := by
      ext y
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : y < x
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨le_of_not_gt h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.le.trans hxc.le⟩
        · exact ⟨hex.le.trans h1, h2⟩
    have hdisj : Disjoint (Set.Ico e x) (Set.Icc x c) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      exact not_lt_of_ge hy2.1 hy1.2
    have h2_le : ∫⁻ y in Set.Icc x c, g y ∂ν ≤ ENNReal.ofReal (2 * (x - e)) * ν (Set.Icc x c) := by
      rw [← lintegral_indicator measurableSet_Icc (f := g)]
      rw [← setLIntegral_const, ← lintegral_indicator measurableSet_Icc
        (f := fun _ : ℝ => ENNReal.ofReal (2 * (x - e)))]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Set.Icc x c
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        exact hg_Icc_xc y hy
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    have h1_eq : ∫⁻ y in Set.Ico e x, g y ∂ν =
        ENNReal.ofReal κ * ∫⁻ y in Set.Ico e x, ‖y - e‖ₑ ∂ν := by
      rw [setLIntegral_congr_fun measurableSet_Ico hg_Ico_ex]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h1_le : ENNReal.ofReal κ * ∫⁻ y in Set.Ico e x, ‖y - e‖ₑ ∂ν ≤
        ENNReal.ofReal κ * ∫⁻ y in U, ‖y - e‖ₑ ∂ν := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine lintegral_mono_set ?_
      intro y hy
      exact hsubU ⟨hy.1, hy.2.le.trans hxc.le⟩
    have hν_Icc_xc : ν (Set.Icc x c) < ∞ :=
      SpeedSupport.finiteCompact hbase isCompact_Icc hc_sub
    rw [hg_ind, lintegral_indicator measurableSet_Icc, show (Set.Icc e c) = Set.Ico e x ∪ Set.Icc x c from hUnion,
      lintegral_union measurableSet_Icc hdisj, h1_eq]
    have h1_fin : ENNReal.ofReal κ * ∫⁻ y in Set.Ico e x, ‖y - e‖ₑ ∂ν < ∞ :=
      h1_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUfin)
    have h2_fin : ∫⁻ y in Set.Icc x c, g y ∂ν < ∞ :=
      h2_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν_Icc_xc)
    exact ENNReal.add_lt_top.2 ⟨h1_fin, h2_fin⟩
  have hx_cl : x ∈ closure I := subset_closure (interior_subset hx_int)
  have he_cl : e ∈ closure I := he.1
  have hc_mem_I : c ∈ I := interior_subset hc_int
  have hc_cond : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (e : EReal) (c : EReal) := by
    intro y hy hmem
    have hey : (e : EReal) < (y : EReal) := hmem.1
    have hyc : (y : EReal) < (c : EReal) := hmem.2
    have ha_y : a < (y : EReal) := by rwa [← ha]
    have hy_int : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      exact ⟨ha_y, hyc.trans hc_mem_ab.2⟩
    obtain ⟨z, hz, hzy⟩ := hy_int
    have hzy' : z = y := EReal.coe_injective hzy
    exact Set.disjoint_left.1 hdisj (hzy' ▸ hz) hy
  have hd_cond : ∀ y : ℝ, (y : EReal) = (e : EReal) ∨ (y : EReal) = (c : EReal) → y ∈ closure I := by
    intro y hy
    rcases hy with h | h
    · have hy' : y = e := EReal.coe_injective h
      rw [hy']
      exact he_cl
    · have hy' : y = c := EReal.coe_injective h
      rw [hy']
      exact subset_closure hc_mem_I
  have hmean_eq : ∫⁻ ω, timeToENNReal (firstHitTimePair (e : EReal) (c : EReal) ω.1) ∂P (x : EReal) =
      ∫⁻ y, intervalGreenFunction (e : EReal) (c : EReal) x y ∂ν := by
    obtain ⟨W, hw⟩ := exists_isRealBrownianFamily
    rw [lintegral_exit_changed_eq hν hbase hw hx_cl (a := (e : EReal)) (b := (c : EReal))]
    have hpot := ExitPotential.potential hbase hw
      (a := (e : EReal)) (b := (c : EReal))
      (EReal.coe_le_coe_iff.2 hex.le) (EReal.coe_le_coe_iff.2 hxc.le) hc_cond hd_cond
      (f := fun _ : ℝ => (1 : ℝ≥0∞)) measurable_const
    rw [lintegral_congr fun w => setLIntegral_one_lt_exit _] at hpot
    simpa only [mul_one] using hpot
  have hmean_fin : ∫⁻ ω, timeToENNReal (firstHitTimePair (e : EReal) (c : EReal) ω.1) ∂P (x : EReal) < ∞ := by
    rw [hmean_eq]
    exact hgreen_fin
  have hTfin : ∀ᵐ ω ∂P (x : EReal), firstHitTimePair (e : EReal) (c : EReal) ω.1 < ⊤ := by
    have hmeas : Measurable fun ω : ContinuousPath EReal =>
        timeToENNReal (firstHitTimePair (e : EReal) (c : EReal) ω.1) :=
      Kallenberg.Internal.Feller.measurable_timeToENNReal_comp
        (fun t => (HitEvents.hit_pair (e : EReal) (c : EReal)).measurable' measurableSet_Ioi)
    filter_upwards [ae_lt_top hmeas hmean_fin.ne] with ω hω
    exact (timeToENNReal_lt_top_iff _).1 hω
  let bseq : ℕ → ℝ := fun n => e + (x - e) / ((n : ℝ) + 2)
  have he_lt_b : ∀ n, e < bseq n := by
    intro n
    dsimp only [bseq]
    have hpos : 0 < (x - e) / ((n : ℝ) + 2) := by positivity
    linarith
  have hb_lt_x : ∀ n, bseq n < x := by
    intro n
    dsimp only [bseq]
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : (x - e) / ((n : ℝ) + 2) < x - e := by
      rw [div_lt_iff₀ hden]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [sub_pos.2 hex]
    linarith
  have hb_int : ∀ n, bseq n ∈ interior I := by
    intro n
    have hb_mem_ab : (bseq n : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [himg]
      refine ⟨?_, (EReal.coe_lt_coe_iff.2 (hb_lt_x n)).trans hx_mem_ab.2⟩
      rw [← ha]
      exact EReal.coe_lt_coe_iff.2 (he_lt_b n)
    obtain ⟨z, hz, hzb⟩ := hb_mem_ab
    have hzb' : z = bseq n := EReal.coe_injective hzb
    rwa [hzb'] at hz
  have hbc : ∀ n, bseq n < c := fun n => lt_trans (hb_lt_x n) hxc
  have hb_anti : Antitone bseq := by
    intro m n hmn
    dsimp only [bseq]
    have hle_den : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : (x - e) / ((n : ℝ) + 2) ≤ (x - e) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (le_of_lt (sub_pos.2 hex)) (by positivity) hle_den
    linarith
  have hb_tendsto : Tendsto bseq atTop (𝓝 e) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr (fun n => ?_)
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : Tendsto (fun n : ℕ => (x - e) * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using h1.const_mul (x - e)
    have h3 : Tendsto (fun n : ℕ => e + (x - e) * (1 / ((n : ℝ) + 2))) atTop (𝓝 (e + 0)) :=
      tendsto_const_nhds.add h2
    rw [add_zero] at h3
    exact h3.congr (fun n => by dsimp only [bseq]; ring)
  have hscale : IsOnNaturalScale I P := isOnNaturalScale_of_isTimeChangeMeasure hp hν
  have hreal : ∀ n, (P (x : EReal)).real
      {w : ContinuousPath EReal | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} =
        (c - x) / (c - bseq n) := by
    intro n
    have hA := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hscale (p := id)
      (a := bseq n) (b := c) (x := x)
      (ha := interior_subset (hb_int n)) (hb := hc_mem_I)
      (hab := lt_trans (hb_lt_x n) hxc) (hx := ⟨(hb_lt_x n).le, hxc.le⟩)
    have hsum := CrossingLaw.measureReal_firstHitTime_lt_add hp
      (a := bseq n) (b := c) (x := x)
      (ha := interior_subset (hb_int n)) (hb := hc_mem_I)
      (hab := (lt_trans (hb_lt_x n) hxc).ne)
      (hx := by
        rw [Set.uIcc_of_le (lt_trans (hb_lt_x n) hxc).le]
        exact ⟨(hb_lt_x n).le, hxc.le⟩)
    have hA' : (P (x : EReal)).real {w : ContinuousPath EReal |
        firstHitTime (c : EReal) w.1 < firstHitTime (bseq n : EReal) w.1} =
        (x - bseq n) / (c - bseq n) := by
      simpa using hA
    rw [hA'] at hsum
    have hden : c - bseq n ≠ 0 := ne_of_gt (sub_pos.2 (lt_trans (hb_lt_x n) hxc))
    field_simp [hden] at hsum
    field_simp [hden]
    linarith
  let A : ℕ → Set (ContinuousPath EReal) := fun n =>
    {w | w.1 0 = (x : EReal)} ∩
      {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n =>
    (((measurable_pi_apply 0).comp measurable_subtype_coe) (measurableSet_singleton _)).inter
      (CrossingLaw.measurableSet_firstHitTime_lt _ _)
  have hA_anti : Antitone A := by
    intro m n hmn w hw
    rcases hw with ⟨h0, hhit⟩
    have hb_le : (bseq n : EReal) ≤ (bseq m : EReal) := EReal.coe_le_coe_iff.2 (hb_anti hmn)
    have hy : (bseq m : EReal) ∈ Set.uIcc (w.1 0) (bseq n : EReal) := by
      rw [h0, Set.mem_uIcc]
      exact Or.inr ⟨hb_le, EReal.coe_le_coe_iff.2 (hb_lt_x m).le⟩
    have hcross := HitEvents.cross w hy
    exact ⟨h0, lt_of_le_of_lt hcross hhit⟩
  have hA_P_eq : ∀ n, P (x : EReal) (A n) =
      P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} := by
    intro n
    have h0 : P (x : EReal) {w | w.1 0 = (x : EReal)}ᶜ = 0 :=
      (ae_iff).1 (hp.ae_eval_zero (x : EReal))
    refine le_antisymm (measure_mono (fun w hw => hw.2)) ?_
    have hsub : {w : ContinuousPath EReal | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} ⊆
        A n ∪ {w | w.1 0 = (x : EReal)}ᶜ := by
      intro w hw
      by_cases hw0 : w.1 0 = (x : EReal)
      · exact Or.inl ⟨hw0, hw⟩
      · exact Or.inr hw0
    calc P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1}
        ≤ P (x : EReal) (A n ∪ {w | w.1 0 = (x : EReal)}ᶜ) := measure_mono hsub
      _ ≤ P (x : EReal) (A n) + P (x : EReal) {w | w.1 0 = (x : EReal)}ᶜ := measure_union_le _ _
      _ = P (x : EReal) (A n) := by rw [h0, add_zero]
  have hA_P : ∀ n, P (x : EReal) (A n) = ENNReal.ofReal ((c - x) / (c - bseq n)) := by
    intro n
    rw [hA_P_eq n]
    have hfinS : P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1} < ∞ :=
      measure_lt_top _ _
    calc P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1}
        = ENNReal.ofReal ((P (x : EReal) {w | firstHitTime (bseq n : EReal) w.1 <
            firstHitTime (c : EReal) w.1}).toReal) := (ENNReal.ofReal_toReal hfinS.ne).symm
      _ = ENNReal.ofReal ((P (x : EReal)).real {w | firstHitTime (bseq n : EReal) w.1 <
            firstHitTime (c : EReal) w.1}) := rfl
      _ = ENNReal.ofReal ((c - x) / (c - bseq n)) := by rw [hreal n]
  have hlim_real : Tendsto (fun n : ℕ => (c - x) / (c - bseq n)) atTop (𝓝 ((c - x) / (c - e))) := by
    refine Tendsto.div tendsto_const_nhds ?_ (ne_of_gt hdiff)
    exact tendsto_const_nhds.sub hb_tendsto
  have hlim_A : Tendsto (fun n : ℕ => P (x : EReal) (A n)) atTop (𝓝 (ENNReal.ofReal ((c - x) / (c - e)))) := by
    have h := (ENNReal.continuous_ofReal.tendsto ((c - x) / (c - e))).comp hlim_real
    exact h.congr (fun n => (hA_P n).symm)
  have hInter : Tendsto (fun n : ℕ => P (x : EReal) (A n)) atTop (𝓝 (P (x : EReal) (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop (μ := P (x : EReal)) (fun n => (hA_meas n).nullMeasurableSet)
      hA_anti ⟨0, (measure_lt_top _ _).ne⟩
  have hInter_val : P (x : EReal) (⋂ n, A n) = ENNReal.ofReal ((c - x) / (c - e)) :=
    tendsto_nhds_unique hInter hlim_A
  have hInter_pos : 0 < P (x : EReal) (⋂ n, A n) := by
    rw [hInter_val]
    exact ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 hxc) hdiff)
  have hInter_sub : (⋂ n, A n) ∩ {w | firstHitTimePair (e : EReal) (c : EReal) w.1 < ⊤} ⊆
      {w | firstHitTime (e : EReal) w.1 < ⊤} := by
    intro w hw
    rcases hw with ⟨hwInter, hTlt⟩
    have hwA : ∀ n, w.1 0 = (x : EReal) ∧
        firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1 :=
      fun n => Set.mem_iInter.1 hwInter n
    by_contra hE
    have hE_top : firstHitTime (e : EReal) w.1 = ⊤ := le_antisymm le_top (not_lt.1 hE)
    have hTc : firstHitTime (c : EReal) w.1 = firstHitTimePair (e : EReal) (c : EReal) w.1 := by
      rw [firstHitTimePair, hE_top, min_eq_right le_top]
    have hTc_lt : firstHitTime (c : EReal) w.1 < ⊤ := hTc ▸ hTlt
    let tn : ℕ → ℝ≥0 := fun n => (firstHitTime (bseq n : EReal) w.1).untopD 0
    have hfin_n : ∀ n, firstHitTime (bseq n : EReal) w.1 < ⊤ :=
      fun n => lt_trans (hwA n).2 hTc_lt
    have htn_eq : ∀ n, firstHitTime (bseq n : EReal) w.1 = (tn n : WithTop ℝ≥0) := by
      intro n
      dsimp only [tn]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (hfin_n n))
      have hr' : firstHitTime (bseq n : EReal) w.1 = (r : WithTop ℝ≥0) := hr.symm
      rw [hr', WithTop.untopD_coe]
    have hwval_n : ∀ n, w.1 (tn n) = (bseq n : EReal) := by
      intro n
      exact ((firstHitTime_eq_coe_iff w.2 (bseq n : EReal) (tn n)).1 (htn_eq n)).1
    have htn_mono : Monotone tn := by
      intro m n hmn
      have hb_le : (bseq n : EReal) ≤ (bseq m : EReal) := EReal.coe_le_coe_iff.2 (hb_anti hmn)
      have hy : (bseq m : EReal) ∈ Set.uIcc (w.1 0) (bseq n : EReal) := by
        rw [(hwA m).1, Set.mem_uIcc]
        exact Or.inr ⟨hb_le, EReal.coe_le_coe_iff.2 (hb_lt_x m).le⟩
      have hcross := HitEvents.cross w hy
      have hcross' : ((tn m : WithTop ℝ≥0) ≤ (tn n : WithTop ℝ≥0)) := by
        rwa [← htn_eq m, ← htn_eq n]
      exact WithTop.coe_le_coe.1 hcross'
    have htc_fin : firstHitTime (c : EReal) w.1 ≠ ⊤ := ne_top_of_lt hTc_lt
    obtain ⟨rc, hrc⟩ := WithTop.ne_top_iff_exists.1 htc_fin
    have hrc' : firstHitTime (c : EReal) w.1 = (rc : WithTop ℝ≥0) := hrc.symm
    have htn_bdd : ∀ n, tn n ≤ rc := by
      intro n
      dsimp only [tn]
      have hlt : firstHitTime (bseq n : EReal) w.1 < firstHitTime (c : EReal) w.1 := (hwA n).2
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (hfin_n n))
      have hr' : firstHitTime (bseq n : EReal) w.1 = (r : WithTop ℝ≥0) := hr.symm
      rw [hr', hrc'] at hlt
      rw [hr', WithTop.untopD_coe]
      exact WithTop.coe_le_coe.1 hlt.le
    let tstar : ℝ≥0 := ⨆ n, tn n
    have hbdd : BddAbove (Set.range tn) :=
      ⟨rc, by rintro y ⟨n, rfl⟩; exact htn_bdd n⟩
    have hstar_le : tstar ≤ rc := by
      change (⨆ n, tn n) ≤ rc
      exact ciSup_le htn_bdd
    have htn_tendsto : Tendsto tn atTop (𝓝 tstar) := by
      refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
      · change a < ⨆ n, tn n at ha
        obtain ⟨n, hn⟩ := (lt_ciSup_iff hbdd).1 ha
        exact eventually_atTop.2 ⟨n, fun m hm => lt_of_lt_of_le hn (htn_mono hm)⟩
      · refine Eventually.of_forall fun n => ?_
        have h1 : tn n ≤ tstar := by
          change tn n ≤ ⨆ k, tn k
          exact le_ciSup hbdd n
        exact lt_of_le_of_lt h1 hb
    have hlim1 : Tendsto (fun n : ℕ => w.1 (tn n)) atTop (𝓝 (w.1 tstar)) :=
      (w.2.tendsto tstar).comp htn_tendsto
    have hlim2 : Tendsto (fun n : ℕ => w.1 (tn n)) atTop (𝓝 (e : EReal)) := by
      have h := (continuous_coe_real_ereal.tendsto e).comp hb_tendsto
      exact h.congr (fun n => (hwval_n n).symm)
    have hwstar : w.1 tstar = (e : EReal) := tendsto_nhds_unique hlim1 hlim2
    have hE_le : firstHitTime (e : EReal) w.1 ≤ (tstar : WithTop ℝ≥0) := by
      unfold firstHitTime
      have htmem : (tstar : WithTop ℝ≥0) ∈ (fun q : ℝ≥0 ↦ (q : WithTop ℝ≥0)) '' {q | w.1 q = (e : EReal)} :=
        ⟨tstar, hwstar, rfl⟩
      exact sInf_le htmem
    exact absurd (hE_top ▸ hE_le.trans_lt (WithTop.coe_lt_top tstar)) (lt_irrefl ⊤)
  have hT0 : P (x : EReal) {w | firstHitTimePair (e : EReal) (c : EReal) w.1 < ⊤}ᶜ = 0 :=
    (ae_iff).1 hTfin
  have hHit_pos : 0 < P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} := by
    have hsub : (⋂ n, A n) ⊆ {w | firstHitTime (e : EReal) w.1 < ⊤} ∪
        {w | firstHitTimePair (e : EReal) (c : EReal) w.1 < ⊤}ᶜ := by
      intro w hw
      by_cases hT : firstHitTimePair (e : EReal) (c : EReal) w.1 < ⊤
      · exact Or.inl (hInter_sub ⟨hw, hT⟩)
      · exact Or.inr hT
    have hle : P (x : EReal) (⋂ n, A n) ≤ P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} := by
      calc P (x : EReal) (⋂ n, A n)
          ≤ P (x : EReal) ({w | firstHitTime (e : EReal) w.1 < ⊤} ∪
              {w | firstHitTimePair (e : EReal) (c : EReal) w.1 < ⊤}ᶜ) := measure_mono hsub
        _ ≤ P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} +
            P (x : EReal) {w | firstHitTimePair (e : EReal) (c : EReal) w.1 < ⊤}ᶜ := measure_union_le _ _
        _ = P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} := by rw [hT0, add_zero]
    exact hInter_pos.trans_le hle
  exact ⟨x, hx_int, hHit_pos.ne'⟩

/-- Helper for the proof of [kallenberg2021], Theorem 33.12: for a finite endpoint `e` of `I`,
outside its interior, the endpoint is absorbing exactly when it is singular for the speed measure,
and it is accessible exactly when the speed measure has a finite first moment relative to `e` on
some neighbourhood. -/
theorem EdgeBehavior.behavior (hp : IsRegularDiffusion I P) (hv : IsTimeChangeMeasure I P ν)
    (he : e ∈ closure I \ interior I) :
    (IsAbsorbingPoint P (e : EReal) ↔ e ∈ ν.singularitySet) ∧
      (IsAccessiblePoint I P e ↔ ∃ U ∈ 𝓝 e, (∫⁻ y in U, ‖y - e‖ₑ ∂ν) < ∞) := by
  obtain ⟨a, b, hab, hcl, himg, hclR, hside⟩ :=
    exists_endpoints hp.ordConnected hp.nonempty_interior he
  rcases hside with ha | hb
  · constructor
    · constructor
      · intro habs
        by_contra hns
        exact not_absorbing_of_not_singular_left hp hv hab hclR himg he ha hns habs
      · intro hsing
        exact absorbing_of_singular hp hv he hsing
    · constructor
      · intro hacc
        exact moment_of_accessible_left hp hv hclR himg he ha hacc
      · intro hmom
        exact accessible_of_moment_left hp hv hab himg he ha hmom
  · constructor
    · constructor
      · intro habs
        by_contra hns
        exact not_absorbing_of_not_singular_right hp hv hab hclR himg he hb hns habs
      · intro hsing
        exact absorbing_of_singular hp hv he hsing
    · constructor
      · intro hacc
        exact moment_of_accessible_right hp hv hclR himg he hb hacc
      · intro hmom
        exact accessible_of_moment_right hp hv hab himg he hb hmom

end Internal.OneDimensionalDiffusions
end Kallenberg
