/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
public import Kallenberg.Internal.OneDimensionalDiffusions.RowComparison
public import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
-- `import all` for the private `continuous_green`, `green_ne_top`, `green_ne_zero`, `isFiniteMeasure_row`
import all Kallenberg.Internal.OneDimensionalDiffusions.RowComparison
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Gluing normalized interior measures

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`: existence of
the interior speed measure on a natural-scale regular diffusion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open OccupationRows

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

namespace InteriorSpeed

/-- Helper definition for the proof of [kallenberg2021], Theorem 33.9: a measure `m` is an interior
speed measure for `P` in `I` when it satisfies the static support and finiteness conditions of
`SpeedSupport.Base`, is carried by the interior of `I`, and reproduces all occupation measures
before exit as densities against the Green function. -/
def Interior (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (m : Measure ℝ) : Prop :=
  SpeedSupport.Base I m ∧ m (interior I)ᶜ = 0 ∧
    ∀ a ∈ interior I, ∀ b ∈ interior I, ∀ x ∈ Set.Ioo a b,
      row P a b x = m.withDensity (intervalGreenFunction a b x)

/-- The Green function of `(a, b)` vanishes at the left endpoint. -/
private lemma green_left_eq_zero (a b x : ℝ) (hab : a < b) :
    intervalGreenFunction (a : EReal) (b : EReal) x a = 0 := by
  rw [intervalGreenFunction_coe, ENNReal.ofReal_eq_zero]
  rcases le_or_gt x a with hxa | hax
  · rw [min_eq_left hxa, max_eq_right hxa]
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have : 2 * (x - a) * (b - a) / (b - a) = 2 * (x - a) := by
      field_simp
    rw [this]
    linarith
  · rw [min_eq_right hax.le, max_eq_left hax.le]
    have : 2 * (a - a) * (b - x) / (b - a) = 0 := by ring
    rw [this]

/-- The Green function of `(a, b)` vanishes at the right endpoint. -/
private lemma green_right_eq_zero (a b x : ℝ) (hab : a < b) :
    intervalGreenFunction (a : EReal) (b : EReal) x b = 0 := by
  rw [intervalGreenFunction_coe, ENNReal.ofReal_eq_zero]
  rcases le_or_gt x b with hxb | hbx
  · rw [min_eq_left hxb, max_eq_right hxb]
    have : 2 * (x - a) * (b - b) / (b - a) = 0 := by ring
    rw [this]
  · rw [min_eq_right hbx.le, max_eq_left hbx.le]
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    have : 2 * (b - a) * (b - x) / (b - a) = 2 * (b - x) := by
      field_simp
    rw [this]
    linarith

/-- The Green function of `(a, b)` vanishes outside the open interval in the second variable. -/
private lemma green_eq_zero_of_notMem {a b x y : ℝ} (hx : x ∈ Set.Ioo a b)
    (hy : y ∉ Set.Ioo a b) : intervalGreenFunction (a : EReal) (b : EReal) x y = 0 := by
  rw [intervalGreenFunction_coe, ENNReal.ofReal_eq_zero]
  have hba : 0 < b - a := sub_pos.2 (hx.1.trans hx.2)
  rcases le_or_gt y a with hya | hay
  · have hyx : y ≤ x := hya.trans hx.1.le
    rw [min_eq_right hyx, max_eq_left hyx]
    have h1 : 2 * (y - a) ≤ 0 := by linarith
    have h2 : 0 ≤ b - x := by linarith [hx.2]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) hba.le
  · have hb : b ≤ y := by
      by_contra hlt
      exact hy ⟨hay, lt_of_not_ge hlt⟩
    have hxy : x ≤ y := hx.2.le.trans hb
    rw [min_eq_left hxy, max_eq_right hxy]
    have h1 : 0 ≤ 2 * (x - a) := by linarith [hx.1]
    have h2 : b - y ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) hba.le

/-- The normalized measure on `(a, b)` obtained from the occupation measure started at `r` by
dividing by the Green function at `r`. -/
private noncomputable def normalizedRow (P : Kernel EReal (ContinuousPath EReal)) (a b r : ℝ) : Measure ℝ :=
  (row P a b r).withDensity fun y ↦
    if y ∈ Set.Ioo a b then (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹ else 0

/-- The normalized measure is carried by the open interval `(a, b)`. -/
private lemma normalizedRow_support (P : Kernel EReal (ContinuousPath EReal)) (a b r : ℝ) :
    normalizedRow P a b r (Set.Ioo a b)ᶜ = 0 := by
  rw [normalizedRow, withDensity_apply _ (isOpen_Ioo.measurableSet.compl)]
  refine setLIntegral_eq_zero (isOpen_Ioo.measurableSet.compl) fun y hy => ?_
  have hy' : y ∉ Set.Ioo a b := hy
  simp [hy']

/-- A row is the normalized measure weighted by the Green function. -/
private lemma row_withDensity_normalized (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {a b r x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hr : r ∈ Set.Ioo a b) (hx : x ∈ Set.Ioo a b) :
    row P a b x = (normalizedRow P a b r).withDensity (intervalGreenFunction (a : EReal) (b : EReal) x) := by
  have hnorm := RowComparison.normalized hp hs ha hb hx hr
  have hf : Measurable (fun y : ℝ ↦
      if y ∈ Set.Ioo a b then (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹ else 0) := by
    exact Measurable.ite isOpen_Ioo.measurableSet (RowComparison.continuous_green a b r).measurable.inv
      measurable_const
  have hgx : Measurable (intervalGreenFunction (a : EReal) (b : EReal) x) :=
    (RowComparison.continuous_green a b x).measurable
  have h1 : (normalizedRow P a b r).withDensity (intervalGreenFunction (a : EReal) (b : EReal) x) =
      (row P a b r).withDensity ((fun y : ℝ ↦
        if y ∈ Set.Ioo a b then (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹ else 0) *
          intervalGreenFunction (a : EReal) (b : EReal) x) := by
    rw [normalizedRow, withDensity_mul _ hf hgx]
  rw [h1, hnorm]
  refine withDensity_congr_ae ?_
  filter_upwards [(total hp hr).2] with y hy
  simp only [Pi.mul_apply, ite_eq_left hy, div_eq_mul_inv, mul_comm]

/-- On a compact subinterval of `(a, b)`, the normalized measure has finite mass. -/
private lemma normalizedRow_finite_compact (hp : IsRegularDiffusion I P)
    {a b c d r : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hr : r ∈ Set.Ioo a b)
    (hac : a < c) (hcd : c < d) (hdb : d < b) :
    normalizedRow P a b r (Set.Icc c d) < ∞ := by
  have hrowfin : IsFiniteMeasure (row P a b r) := RowComparison.isFiniteMeasure_row hp ha hb hr
  let δ : ℝ := 2 * min (r - a) (c - a) * min (b - r) (b - d) / (b - a)
  have hmin1 : 0 < min (r - a) (c - a) := lt_min (sub_pos.2 hr.1) (sub_pos.2 hac)
  have hmin2 : 0 < min (b - r) (b - d) := lt_min (sub_pos.2 hr.2) (sub_pos.2 hdb)
  have hba : 0 < b - a := sub_pos.2 (hac.trans (hcd.trans hdb))
  have hδ_eq : δ = 2 * (min (r - a) (c - a) * min (b - r) (b - d)) / (b - a) := by
    dsimp only [δ]
    ring
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    positivity
  have hbound : ∀ y ∈ Set.Icc c d,
      (if y ∈ Set.Ioo a b then (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹ else 0) ≤
        ENNReal.ofReal δ⁻¹ := by
    intro y hy
    have hy_ab : y ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hac hy.1, lt_of_le_of_lt hy.2 hdb⟩
    rw [ite_eq_left hy_ab]
    have hgreen : ENNReal.ofReal δ ≤ intervalGreenFunction (a : EReal) (b : EReal) r y := by
      rw [intervalGreenFunction_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmina : min (r - a) (c - a) ≤ min r y - a := by
        have hminrc : min r c ≤ min r y := min_le_min le_rfl hy.1
        have hmin_sub : min r c - a = min (r - a) (c - a) := by
          rcases le_total r c with hrc | hcr
          · rw [min_eq_left hrc, min_eq_left (sub_le_sub_right hrc a)]
          · rw [min_eq_right hcr, min_eq_right (sub_le_sub_right hcr a)]
        rw [← hmin_sub]
        exact sub_le_sub_right hminrc a
      have hminb : min (b - r) (b - d) ≤ b - max r y := by
        have hmaxrd : max r y ≤ max r d := max_le_max le_rfl hy.2
        have hsubmax : b - max r d = min (b - r) (b - d) := by
          rcases le_total r d with hrd | hdr
          · rw [max_eq_right hrd, min_eq_right (by linarith)]
          · rw [max_eq_left hdr, min_eq_left (by linarith)]
        linarith
      have hmul : min (r - a) (c - a) * min (b - r) (b - d) ≤
          (min r y - a) * (b - max r y) :=
        mul_le_mul hmina hminb hmin2.le (by linarith)
      rw [hδ_eq]
      exact div_le_div_of_nonneg_right (by linarith) hba.le
    calc (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹
        ≤ (ENNReal.ofReal δ)⁻¹ := ENNReal.inv_le_inv' hgreen
      _ = ENNReal.ofReal δ⁻¹ := (ENNReal.ofReal_inv_of_pos hδ_pos).symm
  have hfin := hrowfin.measure_univ_lt_top
  calc normalizedRow P a b r (Set.Icc c d)
      = ∫⁻ y in Set.Icc c d, (if y ∈ Set.Ioo a b then
          (intervalGreenFunction (a : EReal) (b : EReal) r y)⁻¹ else 0) ∂row P a b r := by
        rw [normalizedRow, withDensity_apply _ measurableSet_Icc]
    _ ≤ ∫⁻ y in Set.Icc c d, ENNReal.ofReal δ⁻¹ ∂row P a b r :=
        setLIntegral_mono' measurableSet_Icc hbound
    _ = ENNReal.ofReal δ⁻¹ * row P a b r (Set.Icc c d) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal δ⁻¹ * row P a b r Set.univ := by
        gcongr
        exact Set.subset_univ _
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        exact hrowfin.measure_univ_lt_top

/-- The mean exit time from an interval with endpoints in `I` is strictly positive at every interior
point. -/
private lemma meanExitTime_pos (hp : IsRegularDiffusion I P) {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) : 0 < meanExitTime P a b x := by
  have := hp.isMarkovKernel
  have hne_zero : meanExitTime P a b x ≠ 0 := by
    intro hzero
    have hmeas : Measurable fun w : ContinuousPath EReal =>
        timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1) :=
      Kallenberg.Internal.Feller.measurable_timeToENNReal_comp fun t =>
        (HitEvents.hit_pair (a : EReal) (b : EReal)).measurable' measurableSet_Ioi
    have hae : (fun w : ContinuousPath EReal =>
        timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1)) =ᵐ[P (x : EReal)] 0 :=
      (lintegral_eq_zero_iff hmeas).1 hzero
    have hpos_ae : ∀ᵐ w ∂P (x : EReal),
        0 < timeToENNReal (firstHitTimePair (a : EReal) (b : EReal) w.1) := by
      filter_upwards [hp.ae_eval_zero (x : EReal)] with w hw
      have hfirst : 0 < firstHitTimePair (a : EReal) (b : EReal) w.1 := by
        have hpa : 0 < firstHitTime (a : EReal) w.1 := by
          by_contra hle
          have h0 : firstHitTime (a : EReal) w.1 = 0 := le_antisymm (not_lt.1 hle) zero_le
          have hwa : w.1 0 = (a : EReal) := ((firstHitTime_eq_coe_iff w.2 (a : EReal) 0).1 h0).1
          rw [hw] at hwa
          exact EReal.coe_ne_coe_iff.2 hx.1.ne' hwa
        have hpb : 0 < firstHitTime (b : EReal) w.1 := by
          by_contra hle
          have h0 : firstHitTime (b : EReal) w.1 = 0 := le_antisymm (not_lt.1 hle) zero_le
          have hwb : w.1 0 = (b : EReal) := ((firstHitTime_eq_coe_iff w.2 (b : EReal) 0).1 h0).1
          rw [hw] at hwb
          exact EReal.coe_ne_coe_iff.2 hx.2.ne hwb
        exact lt_min hpa hpb
      rcases eq_or_ne (firstHitTimePair (a : EReal) (b : EReal) w.1) ⊤ with htop | hne
      · rw [htop]
        change (0 : ℝ≥0∞) < ∞
        simp
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
        have htt : 0 < t := by
          have h' : (0 : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := by
            rw [ht]
            exact hfirst
          exact WithTop.coe_lt_coe.1 h'
        rw [← ht]
        change (0 : ℝ≥0∞) < (t : ℝ≥0∞)
        exact ENNReal.coe_lt_coe.2 htt
    have hfalse : ∀ᵐ w ∂P (x : EReal), False := by
      filter_upwards [hae, hpos_ae] with w hw hwpos
      rw [hw] at hwpos
      exact lt_irrefl 0 hwpos
    have hzero_univ : P (x : EReal) Set.univ = 0 := by
      have h := ae_iff.mp hfalse
      simpa only [not_false_eq_true, Set.ofPred_true] using h
    rw [measure_univ] at hzero_univ
    exact one_ne_zero hzero_univ
  exact pos_iff_ne_zero.2 hne_zero

/-- Restarting the occupation measure at the exit from a subinterval: the occupation measure in
`(a, b)` started in `(c, d)` is the occupation measure in `(c, d)`, followed by the occupation
measures in `(a, b)` started at the two exit points, weighted by the linear exit probabilities. -/
private theorem row_restart_exit (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {a b c d x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hx : x ∈ Set.Ioo c d) :
    row P a b x = row P c d x + ENNReal.ofReal ((d - x) / (d - c)) • row P a b c +
      ENNReal.ofReal ((x - c) / (d - c)) • row P a b d := by
  classical
  have : IsMarkovKernel P := hp.isMarkovKernel
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hI := hp.toIsDiffusion.ordConnected
  have hc : c ∈ I := hI.out ha hb ⟨hac.le, hcd.le.trans hdb.le⟩
  have hd : d ∈ I := hI.out ha hb ⟨hac.le.trans hcd.le, hdb.le⟩
  have hxab : x ∈ Set.Ioo a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
  refine Measure.ext fun B hB => ?_
  let τ : ContinuousPath EReal → WithTop ℝ≥0 := fun w => firstHitTimePair (a : EReal) (b : EReal) w.1
  let σ : ContinuousPath EReal → WithTop ℝ≥0 := fun w => firstHitTimePair (c : EReal) (d : EReal) w.1
  let F : ContinuousPath EReal × ℝ≥0 → ℝ≥0∞ := fun p =>
    B.indicator (fun _ => (1 : ℝ≥0∞)) (p.1.1 p.2).toReal
  have hF : Measurable F := by
    have hind : Measurable fun y : ℝ => B.indicator (fun _ => (1 : ℝ≥0∞)) y :=
      measurable_const.indicator hB
    exact hind.comp measurable_map_toReal
  have hτ_stop : IsStoppingTime (Filtration.pathRightCont Continuous) τ :=
    HitEvents.hit_pair (a : EReal) (b : EReal)
  have hσ_stop : IsStoppingTime (Filtration.pathRightCont Continuous) σ :=
    HitEvents.hit_pair (c : EReal) (d : EReal)
  have hτ_meas : Measurable τ := hτ_stop.measurable'
  have hσ_meas : Measurable σ := hσ_stop.measurable'
  have hU : MeasurableSet {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1} :=
    measurable_set_before hτ_stop
  let g : ContinuousPath EReal → ℝ≥0∞ := fun v =>
    ∫⁻ u : ℝ≥0, {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1}.indicator F (v, u) ∂lebesgueNNReal
  have hg : Measurable g := (hF.indicator hU).lintegral_prod_right'
  have hg_eq (v : ContinuousPath EReal) :
      g v = ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < τ v}, F (v, u) ∂lebesgueNNReal := by
    rw [← lintegral_indicator (measurableSet_lt WithTop.continuous_coe.measurable measurable_const)]
    change (∫⁻ u, {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1}.indicator F (v, u) ∂lebesgueNNReal) = _
    refine lintegral_congr fun u => ?_
    by_cases hu : (u : WithTop ℝ≥0) < τ v
    · rw [Set.indicator_of_mem (show (v, u) ∈ {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1} from hu),
        Set.indicator_of_mem (show u ∈ {u : ℝ≥0 | (u : WithTop ℝ≥0) < τ v} from hu)]
    · rw [Set.indicator_of_notMem (show (v, u) ∉ {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1} from hu),
        Set.indicator_of_notMem (show u ∉ {u : ℝ≥0 | (u : WithTop ℝ≥0) < τ v} from hu)]
  have hg_row (y : ℝ) : ∫⁻ v, g v ∂P (y : EReal) = row P a b y B := by
    rw [row_apply (a := a) (b := b) (x := y) hB]
    refine lintegral_congr fun v => ?_
    exact hg_eq v
  have hσ_le_τ : ∀ᵐ w ∂P (x : EReal), σ w ≤ τ w := by
    filter_upwards [hp.ae_eval_zero (x : EReal)] with w hw
    have hca : firstHitTime (c : EReal) w.1 ≤ firstHitTime (a : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw, Set.uIcc_of_ge (EReal.coe_le_coe (hac.trans hx.1).le)]
      exact ⟨EReal.coe_le_coe hac.le, EReal.coe_le_coe hx.1.le⟩
    have hdb : firstHitTime (d : EReal) w.1 ≤ firstHitTime (b : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw, Set.uIcc_of_le (EReal.coe_le_coe (hx.2.le.trans hdb.le))]
      exact ⟨EReal.coe_le_coe hx.2.le, EReal.coe_le_coe hdb.le⟩
    exact min_le_min hca hdb
  have hτ_ae_fin : ∀ᵐ w ∂P (x : EReal), τ w < ⊤ :=
    CrossingLaw.ae_firstHitTimePair_lt_top hp ha hb (Set.Icc_subset_uIcc ⟨hxab.1.le, hxab.2.le⟩)
  let Spre : Set (ContinuousPath EReal × ℝ≥0) :=
    {p | (p.2 : WithTop ℝ≥0) < τ p.1 ∧ (p.2 : WithTop ℝ≥0) < σ p.1}
  have hSpre : MeasurableSet Spre :=
    (measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hτ_meas.comp measurable_fst)).inter
      (measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hσ_meas.comp measurable_fst))
  have hpre_meas : Measurable fun w : ContinuousPath EReal =>
      ∫⁻ s : ℝ≥0, Spre.indicator F (w, s) ∂lebesgueNNReal :=
    (hF.indicator hSpre).lintegral_prod_right'
  have hpre_eq (w : ContinuousPath EReal) :
      (∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w}, F (w, s) ∂lebesgueNNReal) =
        ∫⁻ s : ℝ≥0, Spre.indicator F (w, s) ∂lebesgueNNReal := by
    have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w} =
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ w} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    have hmeas : MeasurableSet ({s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} ∩
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ w}) :=
      (measurableSet_lt WithTop.continuous_coe.measurable measurable_const).inter
        (measurableSet_lt WithTop.continuous_coe.measurable measurable_const)
    rw [hset, ← lintegral_indicator hmeas]
    refine lintegral_congr fun s => ?_
    by_cases hs : (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w
    · rw [Set.indicator_of_mem (show (w, s) ∈ Spre from hs),
        Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} ∩
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ w} from ⟨hs.1, hs.2⟩)]
    · rw [Set.indicator_of_notMem (show (w, s) ∉ Spre from hs),
        Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} ∩
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ w} from fun h => hs ⟨h.1, h.2⟩)]
  have hrow_split : row P a b x B =
      (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
        F (w, s) ∂lebesgueNNReal ∂P (x : EReal)) +
      (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
        F (w, s) ∂lebesgueNNReal ∂P (x : EReal)) := by
    rw [row_apply (a := a) (b := b) (x := x) hB]
    have hinner : ∀ w : ContinuousPath EReal,
        ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, F (w, s) ∂lebesgueNNReal =
          (∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
            F (w, s) ∂lebesgueNNReal) +
          (∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
            F (w, s) ∂lebesgueNNReal) := by
      intro w
      have hS_w : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} :=
        measurableSet_lt WithTop.continuous_coe.measurable measurable_const
      have hBpost_w : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} :=
        hS_w.inter (measurableSet_le measurable_const WithTop.continuous_coe.measurable)
      have h := lintegral_inter_add_sdiff (μ := lebesgueNNReal) (f := fun s => F (w, s))
        (A := {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w})
        (B := {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)}) hBpost_w
      have hinter : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} ∩
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} =
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} := by
        ext s
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have hsdiff : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} \
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} =
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w} := by
        ext s
        rw [Set.mem_sdiff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          by_contra hge
          exact h2 ⟨h1, le_of_not_gt hge⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rintro ⟨_, h3⟩
          exact (not_lt_of_ge h3) h2
      rw [hinter, hsdiff, add_comm] at h
      exact h.symm
    have hpre_meas' : Measurable fun w : ContinuousPath EReal =>
        ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
          F (w, s) ∂lebesgueNNReal := by
      convert hpre_meas using 1
      ext w
      exact hpre_eq w
    rw [lintegral_congr hinner, lintegral_add_left hpre_meas']
  have hpre_val : (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
      F (w, s) ∂lebesgueNNReal ∂P (x : EReal)) = row P c d x B := by
    have h1 : ∀ᵐ w ∂P (x : EReal),
        ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
          F (w, s) ∂lebesgueNNReal =
        ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ w}, F (w, s) ∂lebesgueNNReal := by
      filter_upwards [hσ_le_τ] with w hw
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w} =
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ w} := by
        ext s
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hw, h⟩⟩
      rw [hset]
    calc (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
          F (w, s) ∂lebesgueNNReal ∂P (x : EReal))
        = ∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < σ w}, F (w, s) ∂lebesgueNNReal ∂P (x : EReal) :=
          lintegral_congr_ae h1
      _ = row P c d x B := (row_apply (a := c) (b := d) (x := x) hB).symm
  let E : Set (ContinuousPath EReal) := {w | σ w < τ w}
  have hE_amb : MeasurableSet[hσ_stop.ambientSpace] E := by
    have h1 := Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hσ_stop _
      (IsStoppingTime.measurableSet_stopping_time_le hτ_stop hσ_stop).compl
    convert h1 using 1
    ext w
    simp [E, τ, σ]
  have hE_meas : MeasurableSet E := hE_amb.1
  have hpost_inner : ∀ᵐ w ∂P (x : EReal),
      ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
        F (w, s) ∂lebesgueNNReal =
      E.indicator (fun w => g (w.shift ((σ w).untopD 0))) w := by
    filter_upwards [hτ_ae_fin] with w hw
    by_cases hEw : w ∈ E
    · have hσ_lt : σ w < τ w := hEw
      have hσ_ne : σ w ≠ ⊤ := ne_top_of_lt (hσ_lt.trans_le le_top)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hσ_ne
      have hτ_ne : τ w ≠ ⊤ := ne_of_lt hw
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hτ_ne
      have hr_lt_T : r < T := by
        rw [← WithTop.coe_lt_coe, hr, hT]
        exact hσ_lt
      have hrT : r ≤ T := hr_lt_T.le
      have hun : (σ w).untopD 0 = r := by rw [← hr, WithTop.untopD_coe]
      rw [Set.indicator_of_mem hEw, hun]
      have hSet : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} = Set.Ico r T := by
        ext s
        rw [Set.mem_ofPred_eq, Set.mem_Ico, ← hT, ← hr, WithTop.coe_lt_coe, WithTop.coe_le_coe]
        exact and_comm
      rw [hSet, setLIntegral_congr (ae_eq_Ioc_Ico r T).symm]
      have hT_eq : r + (T - r) = T := add_tsub_cancel_of_le hrT
      have hIoc : Set.Ioc r T = Set.Ioc r (r + (T - r)) := by rw [hT_eq]
      rw [hIoc, lintegral_Ioc_add_eq r (T - r)]
      have hle : (r : WithTop ℝ≥0) ≤ τ w := by
        rw [hr]
        exact hσ_lt.le
      have hres : τ w = (r : WithTop ℝ≥0) + τ (w.shift r) :=
        HitEvents.residual_pair w (a : EReal) (b : EReal) r hle
      have hshift_ne : τ (w.shift r) ≠ ⊤ := by
        intro htop
        rw [htop, WithTop.add_top, ← hT] at hres
        exact WithTop.coe_ne_top hres
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hshift_ne
      have htT : r + t = T := by
        have h1 : (T : WithTop ℝ≥0) = ((r + t : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hT, hres, ← ht, ← WithTop.coe_add]
        exact WithTop.coe_inj.1 h1.symm
      have htr : t = T - r := by rw [← htT, add_tsub_cancel_left]
      have hτshift : τ (w.shift r) = ((T - r : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← ht, htr]
      rw [hg_eq (w.shift r), hτshift]
      have hIoc_lt : Set.Ioc 0 (T - r) =ᵐ[lebesgueNNReal]
          {u : ℝ≥0 | (u : WithTop ℝ≥0) < ((T - r : ℝ≥0) : WithTop ℝ≥0)} := by
        have h1 : {u : ℝ≥0 | (u : WithTop ℝ≥0) < ((T - r : ℝ≥0) : WithTop ℝ≥0)} = Set.Ico 0 (T - r) := by
          ext u
          rw [Set.mem_ofPred_eq, Set.mem_Ico, WithTop.coe_lt_coe]
          exact ⟨fun h => ⟨zero_le, h⟩, fun h => h.2⟩
        rw [h1]
        exact ae_eq_Ioc_Ico 0 (T - r)
      rw [setLIntegral_congr hIoc_lt]
      have hshift_coord : ∀ u : ℝ≥0, (w.shift r).1 u = w.1 (r + u) := by
        intro u
        change w.1 (u + r) = w.1 (r + u)
        rw [add_comm u r]
      have hFshift : ∀ u : ℝ≥0, F (w, r + u) = F (w.shift r, u) := by
        intro u
        simp only [F, hshift_coord u]
      rw [lintegral_congr fun u => hFshift u]
    · have hEw' : τ w ≤ σ w := not_lt.1 hEw
      have hempty : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact (not_lt_of_ge hEw') (h2.trans_lt h1)
      rw [hempty, Set.indicator_of_notMem hEw]
      simp
  have hpost_rewrite : (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
      F (w, s) ∂lebesgueNNReal ∂P (x : EReal)) =
      ∫⁻ w, E.indicator (fun w => g (w.shift ((σ w).untopD 0))) w ∂P (x : EReal) :=
    lintegral_congr_ae hpost_inner
  have hrestart : ∫⁻ w in E, g (w.shift ((σ w).untopD 0)) ∂P (x : EReal) =
      ∫⁻ w in E, ∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0)) ∂P (x : EReal) := by
    have hE_fin : ∀ w ∈ E, σ w ≠ ⊤ := fun w hw => ne_top_of_lt (hw.trans_le le_top)
    exact Restart.restart hp.toIsDiffusion (x : EReal) hσ_stop hE_amb hE_fin hg
  let A1 : Set (ContinuousPath EReal) :=
    {w | firstHitTime (c : EReal) w.1 < firstHitTime (d : EReal) w.1}
  let A2 : Set (ContinuousPath EReal) :=
    {w | firstHitTime (d : EReal) w.1 < firstHitTime (c : EReal) w.1}
  have hA1_meas : MeasurableSet A1 := CrossingLaw.measurableSet_firstHitTime_lt (d : EReal) (c : EReal)
  have hA2_meas : MeasurableSet A2 := CrossingLaw.measurableSet_firstHitTime_lt (c : EReal) (d : EReal)
  have hstate_of_lt : ∀ w : ContinuousPath EReal,
      firstHitTime (c : EReal) w.1 < firstHitTime (d : EReal) w.1 →
      w.1 ((σ w).untopD 0) = (c : EReal) := by
    intro w hw
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hw)
    have hσeq : σ w = firstHitTime (c : EReal) w.1 := min_eq_left hw.le
    have hun : (σ w).untopD 0 = r := by rw [hσeq, ← hr, WithTop.untopD_coe]
    rw [hun]
    exact ((firstHitTime_eq_coe_iff w.2 (c : EReal) r).1 hr.symm).1
  have hstate_of_gt : ∀ w : ContinuousPath EReal,
      firstHitTime (d : EReal) w.1 < firstHitTime (c : EReal) w.1 →
      w.1 ((σ w).untopD 0) = (d : EReal) := by
    intro w hw
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hw)
    have hσeq : σ w = firstHitTime (d : EReal) w.1 := min_eq_right hw.le
    have hun : (σ w).untopD 0 = r := by rw [hσeq, ← hr, WithTop.untopD_coe]
    rw [hun]
    exact ((firstHitTime_eq_coe_iff w.2 (d : EReal) r).1 hr.symm).1
  have hE_split : E = (E ∩ A1) ∪ (E ∩ A2) := by
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have hσ_fin : σ w < ⊤ := hw.trans_le le_top
      have hne : firstHitTime (c : EReal) w.1 ≠ firstHitTime (d : EReal) w.1 := by
        intro heq
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hσ_fin)
        have hmin : σ w = firstHitTime (c : EReal) w.1 := by dsimp only [σ]; rw [firstHitTimePair, heq, min_self]
        have hr_c : firstHitTime (c : EReal) w.1 = (r : WithTop ℝ≥0) := by
          rw [← hmin, ← hr]
        have hrc : w.1 r = (c : EReal) := ((firstHitTime_eq_coe_iff w.2 (c : EReal) r).1 hr_c).1
        have hrd : w.1 r = (d : EReal) :=
          ((firstHitTime_eq_coe_iff w.2 (d : EReal) r).1 (by rw [← heq, hr_c])).1
        exact hcd.ne (EReal.coe_injective (hrc.symm.trans hrd))
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rcases hw with ⟨hE, _⟩ | ⟨hE, _⟩ <;> exact hE
  have hdisj_EA : Disjoint (E ∩ A1) (E ∩ A2) := by
    refine Set.disjoint_left.2 fun w h1 h2 => ?_
    have h1' : firstHitTime (c : EReal) w.1 < firstHitTime (d : EReal) w.1 := h1.2
    have h2' : firstHitTime (d : EReal) w.1 < firstHitTime (c : EReal) w.1 := h2.2
    exact lt_asymm h1' h2' 
  have hsplit_E : ∫⁻ w in E, (∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0))) ∂P (x : EReal) =
      (∫⁻ w in E ∩ A1, (∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0))) ∂P (x : EReal)) +
      (∫⁻ w in E ∩ A2, (∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0))) ∂P (x : EReal)) := by
    conv_lhs => rw [hE_split]
    exact lintegral_union (hE_meas.inter hA2_meas) hdisj_EA
  have hterm1 : ∫⁻ w in E ∩ A1, (∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0))) ∂P (x : EReal) =
      row P a b c B * P (x : EReal) (E ∩ A1) := by
    have hval : ∀ w ∈ E ∩ A1, (∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0))) = row P a b c B := by
      intro w hw
      rw [hstate_of_lt w hw.2, hg_row c]
    rw [setLIntegral_congr_fun (hE_meas.inter hA1_meas) hval, setLIntegral_const]
  have hterm2 : ∫⁻ w in E ∩ A2, (∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0))) ∂P (x : EReal) =
      row P a b d B * P (x : EReal) (E ∩ A2) := by
    have hval : ∀ w ∈ E ∩ A2, (∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0))) = row P a b d B := by
      intro w hw
      rw [hstate_of_gt w hw.2, hg_row d]
    rw [setLIntegral_congr_fun (hE_meas.inter hA2_meas) hval, setLIntegral_const]
  have hA1_sub : ∀ w, w.1 0 = (x : EReal) → w ∈ A1 → w ∈ E := by
    intro w hw0 hA1
    have hca : firstHitTime (c : EReal) w.1 ≤ firstHitTime (a : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw0, Set.uIcc_of_ge (EReal.coe_le_coe (hac.trans hx.1).le)]
      exact ⟨EReal.coe_le_coe hac.le, EReal.coe_le_coe hx.1.le⟩
    have hd_le_b : firstHitTime (d : EReal) w.1 ≤ firstHitTime (b : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw0, Set.uIcc_of_le (EReal.coe_le_coe (hx.2.le.trans hdb.le))]
      exact ⟨EReal.coe_le_coe hx.2.le, EReal.coe_le_coe hdb.le⟩
    have hca_strict : firstHitTime (c : EReal) w.1 < firstHitTime (a : EReal) w.1 := by
      refine lt_of_le_of_ne hca ?_
      intro heq
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (show firstHitTime (c : EReal) w.1 < firstHitTime (d : EReal) w.1 from hA1))
      have hrc : w.1 r = (c : EReal) := ((firstHitTime_eq_coe_iff w.2 (c : EReal) r).1 hr.symm).1
      have hra_eq : firstHitTime (a : EReal) w.1 = (r : WithTop ℝ≥0) := by rw [← heq, ← hr]
      have hra : w.1 r = (a : EReal) := ((firstHitTime_eq_coe_iff w.2 (a : EReal) r).1 hra_eq).1
      exact hac.ne' (EReal.coe_injective (hrc.symm.trans hra))
    have hmin : firstHitTime (c : EReal) w.1 < firstHitTimePair (a : EReal) (b : EReal) w.1 := by
      rw [firstHitTimePair]
      exact lt_min hca_strict (lt_of_lt_of_le hA1 hd_le_b)
    have hσ_eq : σ w = firstHitTime (c : EReal) w.1 := min_eq_left hA1.le
    show σ w < τ w
    rw [hσ_eq]
    exact hmin
  have hA2_sub : ∀ w, w.1 0 = (x : EReal) → w ∈ A2 → w ∈ E := by
    intro w hw0 hA2
    have hca : firstHitTime (c : EReal) w.1 ≤ firstHitTime (a : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw0, Set.uIcc_of_ge (EReal.coe_le_coe (hac.trans hx.1).le)]
      exact ⟨EReal.coe_le_coe hac.le, EReal.coe_le_coe hx.1.le⟩
    have hd_le_b : firstHitTime (d : EReal) w.1 ≤ firstHitTime (b : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw0, Set.uIcc_of_le (EReal.coe_le_coe (hx.2.le.trans hdb.le))]
      exact ⟨EReal.coe_le_coe hx.2.le, EReal.coe_le_coe hdb.le⟩
    have hdb_strict : firstHitTime (d : EReal) w.1 < firstHitTime (b : EReal) w.1 := by
      refine lt_of_le_of_ne hd_le_b ?_
      intro heq
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (show firstHitTime (d : EReal) w.1 < firstHitTime (c : EReal) w.1 from hA2))
      have hrd : w.1 r = (d : EReal) := ((firstHitTime_eq_coe_iff w.2 (d : EReal) r).1 hr.symm).1
      have hrb_eq : firstHitTime (b : EReal) w.1 = (r : WithTop ℝ≥0) := by rw [← heq, ← hr]
      have hrb : w.1 r = (b : EReal) := ((firstHitTime_eq_coe_iff w.2 (b : EReal) r).1 hrb_eq).1
      exact hdb.ne (EReal.coe_injective (hrd.symm.trans hrb))
    have hmin : firstHitTime (d : EReal) w.1 < firstHitTimePair (a : EReal) (b : EReal) w.1 := by
      rw [firstHitTimePair]
      exact lt_min (lt_of_lt_of_le hA2 hca) hdb_strict
    have hσ_eq : σ w = firstHitTime (d : EReal) w.1 := min_eq_right hA2.le
    show σ w < τ w
    rw [hσ_eq]
    exact hmin
  have hA1_ae : E ∩ A1 =ᵐ[P (x : EReal)] A1 := by
    filter_upwards [hp.ae_eval_zero (x : EReal)] with w hw0
    refine propext ⟨fun h => h.2, fun h => ⟨hA1_sub w hw0 h, h⟩⟩
  have hA2_ae : E ∩ A2 =ᵐ[P (x : EReal)] A2 := by
    filter_upwards [hp.ae_eval_zero (x : EReal)] with w hw0
    refine propext ⟨fun h => h.2, fun h => ⟨hA2_sub w hw0 h, h⟩⟩
  have hprob1 : P (x : EReal) (E ∩ A1) = P (x : EReal) A1 := measure_congr hA1_ae
  have hprob2 : P (x : EReal) (E ∩ A2) = P (x : EReal) A2 := measure_congr hA2_ae
  have hxIcc : x ∈ Set.Icc c d := ⟨hx.1.le, hx.2.le⟩
  have hA2_real : (P (x : EReal)).real A2 = (x - c) / (d - c) := by
    have h := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hs hc hd hcd hxIcc
    simpa [A2] using h
  have hA1_real : (P (x : EReal)).real A1 = (d - x) / (d - c) := by
    have hsum : (P (x : EReal)).real A2 + (P (x : EReal)).real A1 = 1 := by
      simpa [A1, A2] using CrossingLaw.measureReal_firstHitTime_lt_add hp hc hd hcd.ne (Set.Icc_subset_uIcc hxIcc)
    have hdc : d - c ≠ 0 := sub_ne_zero.2 hcd.ne'
    have h1 : (P (x : EReal)).real A1 = 1 - (x - c) / (d - c) := by
      rw [hA2_real] at hsum
      linarith
    rw [h1]
    field_simp [hdc]
    ring
  have hprob_c : P (x : EReal) A1 = ENNReal.ofReal ((d - x) / (d - c)) := by
    rw [← hA1_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (P (x : EReal)) A1)]
  have hprob_d : P (x : EReal) A2 = ENNReal.ofReal ((x - c) / (d - c)) := by
    rw [← hA2_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top (P (x : EReal)) A2)]
  have hpost_val : (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
      F (w, s) ∂lebesgueNNReal ∂P (x : EReal)) =
      ENNReal.ofReal ((d - x) / (d - c)) * row P a b c B +
        ENNReal.ofReal ((x - c) / (d - c)) * row P a b d B := by
    rw [hpost_rewrite, lintegral_indicator hE_meas, hrestart, hsplit_E, hterm1, hterm2,
      hprob1, hprob2, hprob_c, hprob_d]
    rw [mul_comm (row P a b c B), mul_comm (row P a b d B)]
  rw [hrow_split, hpre_val, hpost_val]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_assoc]

/-- The real formula of the Green function, without truncation at zero. -/
private noncomputable def realGreen (u v x y : ℝ) : ℝ :=
  2 * (min x y - u) * (v - max x y) / (v - u)

/-- For finite endpoints, the Green function is the nonnegative part of `realGreen`. -/
private lemma intervalGreenFunction_coe_realGreen (a b x y : ℝ) :
    intervalGreenFunction (a : EReal) (b : EReal) x y = ENNReal.ofReal (realGreen a b x y) := by
  simp [intervalGreenFunction, realGreen]

/-- The real Green function is nonnegative when both variables are in the interval. -/
private lemma realGreen_nonneg {u v x y : ℝ} (huv : u < v)
    (hx : x ∈ Set.Ioo u v) (hy : y ∈ Set.Ioo u v) : 0 ≤ realGreen u v x y := by
  have h1 : 0 ≤ min x y - u := sub_nonneg.2 (le_min hx.1.le hy.1.le)
  have h2 : 0 ≤ v - max x y := sub_nonneg.2 (max_le hx.2.le hy.2.le)
  have h3 : 0 < v - u := sub_pos.2 huv
  unfold realGreen
  positivity

/-- The real Green function is nonnegative when the first variable is in the interval and the second
lies between the endpoints. -/
private lemma realGreen_nonneg_of_mem {u v x y : ℝ} (hx : x ∈ Set.Ioo u v) (hyu : u ≤ y) (hyv : y ≤ v) :
    0 ≤ realGreen u v x y := by
  have h1 : 0 ≤ min x y - u := sub_nonneg.2 (le_min hx.1.le hyu)
  have h2 : 0 ≤ v - max x y := sub_nonneg.2 (max_le hx.2.le hyv)
  have h3 : 0 < v - u := sub_pos.2 (hx.1.trans hx.2)
  unfold realGreen
  positivity

/-- The real Green function is nonpositive when the second variable is at most the left endpoint. -/
private lemma realGreen_nonpos_of_le_left {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hya : y ≤ a) :
    realGreen a b x y ≤ 0 := by
  have hyx : y ≤ x := hya.trans hx.1.le
  have hba : 0 < b - a := sub_pos.2 (hx.1.trans hx.2)
  unfold realGreen
  rw [min_eq_right hyx, max_eq_left hyx]
  have hnum : (y - a) * (b - x) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hya) (sub_nonneg.2 hx.2.le)
  have h2 : 2 * (y - a) * (b - x) ≤ 0 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg h2 hba.le

/-- The real Green function is nonpositive when the second variable is at least the right endpoint.
-/
private lemma realGreen_nonpos_of_right_le {a b x y : ℝ} (hx : x ∈ Set.Ioo a b) (hby : b ≤ y) :
    realGreen a b x y ≤ 0 := by
  have hxy : x ≤ y := hx.2.le.trans hby
  have hba : 0 < b - a := sub_pos.2 (hx.1.trans hx.2)
  unfold realGreen
  rw [min_eq_left hxy, max_eq_right hxy]
  have hnum : (x - a) * (b - y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hx.1.le) (sub_nonpos.2 hby)
  have h2 : 2 * (x - a) * (b - y) ≤ 0 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg h2 hba.le

/-- The chord formula for `realGreen` when `y ≤ c`. -/
private lemma realGreen_chord_left {a b c d x y : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hx : x ∈ Set.Ioo c d) (hya : y ≤ c) :
    realGreen a b x y = ((d - x) / (d - c)) * realGreen a b c y +
      ((x - c) / (d - c)) * realGreen a b d y := by
  have hyx : y ≤ x := hya.trans hx.1.le
  have hyd : y ≤ d := hya.trans hcd.le
  simp only [realGreen, min_eq_right hyx, max_eq_left hyx, min_eq_right hya, max_eq_left hya,
    min_eq_right hyd, max_eq_left hyd]
  have hba : b - a ≠ 0 := (sub_pos.2 (hac.trans (hcd.trans hdb))).ne'
  have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  field_simp
  ring

/-- The chord formula for `realGreen` when `d ≤ y`. -/
private lemma realGreen_chord_right {a b c d x y : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hx : x ∈ Set.Ioo c d) (hdy : d ≤ y) :
    realGreen a b x y = ((d - x) / (d - c)) * realGreen a b c y +
      ((x - c) / (d - c)) * realGreen a b d y := by
  have hxy : x ≤ y := hx.2.le.trans hdy
  have hcy : c ≤ y := hcd.le.trans hdy
  simp only [realGreen, min_eq_left hxy, max_eq_right hxy, min_eq_left hcy, max_eq_right hcy,
    min_eq_left hdy, max_eq_right hdy]
  have hba : b - a ≠ 0 := (sub_pos.2 (hac.trans (hcd.trans hdb))).ne'
  have hdc : d - c ≠ 0 := (sub_pos.2 hcd).ne'
  field_simp
  ring

/-- The pointwise chord formula for the Green function on a subinterval `(c, d)` of `(a, b)`: on the
whole real line, `g_{a,b}(x, y)` is `g_{c,d}(x, y)` plus the two Green functions from the endpoints
of `(c, d)` weighted by the linear exit probabilities. -/
private lemma green_decomposition {a b c d x y : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hx : x ∈ Set.Ioo c d) :
    intervalGreenFunction (a : EReal) (b : EReal) x y =
      intervalGreenFunction (c : EReal) (d : EReal) x y
        + ENNReal.ofReal ((d - x) / (d - c)) * intervalGreenFunction (a : EReal) (b : EReal) c y
        + ENNReal.ofReal ((x - c) / (d - c)) * intervalGreenFunction (a : EReal) (b : EReal) d y := by
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hdc : 0 < d - c := sub_pos.2 hcd
  have hpc_nn : 0 ≤ (d - x) / (d - c) := div_nonneg (sub_nonneg.2 hx.2.le) hdc.le
  have hpd_nn : 0 ≤ (x - c) / (d - c) := div_nonneg (sub_nonneg.2 hx.1.le) hdc.le
  have hxab : x ∈ Set.Ioo a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
  have hcab : c ∈ Set.Ioo a b := ⟨hac, hcd.trans hdb⟩
  have hdab : d ∈ Set.Ioo a b := ⟨hac.trans hcd, hdb⟩
  by_cases hycd : y ∈ Set.Ioo c d
  · have hyab : y ∈ Set.Ioo a b := ⟨hac.trans hycd.1, hycd.2.trans hdb⟩
    have hA : 0 ≤ realGreen c d x y := realGreen_nonneg hcd hx hycd
    have hB : 0 ≤ realGreen a b c y := realGreen_nonneg hab hcab hyab
    have hC : 0 ≤ realGreen a b d y := realGreen_nonneg hab hdab hyab
    have hreal : realGreen a b x y = realGreen c d x y +
        ((d - x) / (d - c)) * realGreen a b c y +
        ((x - c) / (d - c)) * realGreen a b d y := by
      have hc_min : min c y = c := min_eq_left hycd.1.le
      have hc_max : max c y = y := max_eq_right hycd.1.le
      have hd_min : min d y = y := min_eq_right hycd.2.le
      have hd_max : max d y = d := max_eq_left hycd.2.le
      have hba : b - a ≠ 0 := (sub_pos.2 (hac.trans (hcd.trans hdb))).ne'
      have hdc' : d - c ≠ 0 := hdc.ne'
      unfold realGreen
      rw [hc_min, hc_max, hd_min, hd_max]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy]
        field_simp
        ring
      · rw [min_eq_right hyx, max_eq_left hyx]
        field_simp
        ring
    rw [intervalGreenFunction_coe_realGreen, intervalGreenFunction_coe_realGreen,
      intervalGreenFunction_coe_realGreen, intervalGreenFunction_coe_realGreen]
    rw [← ENNReal.ofReal_mul hpc_nn, ← ENNReal.ofReal_mul hpd_nn,
      ← ENNReal.ofReal_add hA (mul_nonneg hpc_nn hB),
      ← ENNReal.ofReal_add (add_nonneg hA (mul_nonneg hpc_nn hB)) (mul_nonneg hpd_nn hC),
      ← hreal]
  · rw [green_eq_zero_of_notMem hx hycd, zero_add]
    rcases le_or_gt y c with hya | hcy
    · have hreal := realGreen_chord_left hac hcd hdb hx hya
      rcases le_or_gt a y with hay | hya'
      · have hB : 0 ≤ realGreen a b c y := realGreen_nonneg_of_mem hcab hay (by linarith [hya, hcd.le, hdb.le])
        have hC : 0 ≤ realGreen a b d y := realGreen_nonneg_of_mem hdab hay (by linarith [hya, hcd.le, hdb.le])
        rw [intervalGreenFunction_coe_realGreen, intervalGreenFunction_coe_realGreen,
          intervalGreenFunction_coe_realGreen]
        rw [← ENNReal.ofReal_mul hpc_nn, ← ENNReal.ofReal_mul hpd_nn,
          ← ENNReal.ofReal_add (mul_nonneg hpc_nn hB) (mul_nonneg hpd_nn hC), ← hreal]
      · have hA : realGreen a b x y ≤ 0 := realGreen_nonpos_of_le_left hxab (le_of_lt hya')
        have hB : realGreen a b c y ≤ 0 := realGreen_nonpos_of_le_left hcab (le_of_lt hya')
        have hC : realGreen a b d y ≤ 0 := realGreen_nonpos_of_le_left hdab (le_of_lt hya')
        simp [intervalGreenFunction_coe_realGreen, ENNReal.ofReal_eq_zero.2 hA,
          ENNReal.ofReal_eq_zero.2 hB, ENNReal.ofReal_eq_zero.2 hC]
    · have hdy : d ≤ y := by
        by_contra hlt
        exact hycd ⟨hcy, lt_of_not_ge hlt⟩
      have hreal := realGreen_chord_right hac hcd hdb hx hdy
      rcases le_or_gt y b with hyb | hby
      · have hB : 0 ≤ realGreen a b c y := realGreen_nonneg_of_mem hcab (by linarith [hdy, hac, hcd])
          (by linarith [hdy, hdb])
        have hC : 0 ≤ realGreen a b d y := realGreen_nonneg_of_mem hdab (by linarith [hdy, hac, hcd])
          (by linarith [hdy, hdb])
        rw [intervalGreenFunction_coe_realGreen, intervalGreenFunction_coe_realGreen,
          intervalGreenFunction_coe_realGreen]
        rw [← ENNReal.ofReal_mul hpc_nn, ← ENNReal.ofReal_mul hpd_nn,
          ← ENNReal.ofReal_add (mul_nonneg hpc_nn hB) (mul_nonneg hpd_nn hC), ← hreal]
      · have hA : realGreen a b x y ≤ 0 := realGreen_nonpos_of_right_le hxab (le_of_lt hby)
        have hB : realGreen a b c y ≤ 0 := realGreen_nonpos_of_right_le hcab (le_of_lt hby)
        have hC : realGreen a b d y ≤ 0 := realGreen_nonpos_of_right_le hdab (le_of_lt hby)
        simp [intervalGreenFunction_coe_realGreen, ENNReal.ofReal_eq_zero.2 hA,
          ENNReal.ofReal_eq_zero.2 hB, ENNReal.ofReal_eq_zero.2 hC]

/-- Cancellation of a finite measure added on the right. -/
private lemma add_right_cancel_of_finite {ν₁ ν₂ η : Measure ℝ} (hη : η Set.univ ≠ ∞)
    (h : ν₁ + η = ν₂ + η) : ν₁ = ν₂ := by
  refine Measure.ext fun B hB => ?_
  have hB_eq := congrArg (fun μ : Measure ℝ => μ B) h
  simp only [Measure.add_apply] at hB_eq
  have hηB : η B ≠ ∞ := ne_top_of_le_ne_top hη (measure_mono (Set.subset_univ B))
  exact WithTop.add_right_cancel hηB hB_eq

/-- The normalized measure on `(a, b)` reproduces the occupation measure on every subinterval
`(c, d)` whose closure lies in `(a, b)`. -/
private theorem row_eq_of_closure_subset (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {a b c d r x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hr : r ∈ Set.Ioo a b) (hx : x ∈ Set.Ioo c d) :
    row P c d x = (normalizedRow P a b r).withDensity (intervalGreenFunction (c : EReal) (d : EReal) x) := by
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hcab : c ∈ Set.Ioo a b := ⟨hac, hcd.trans hdb⟩
  have hdab : d ∈ Set.Ioo a b := ⟨hac.trans hcd, hdb⟩
  have hxab : x ∈ Set.Ioo a b := ⟨hac.trans hx.1, hx.2.trans hdb⟩
  let p_c : ℝ≥0∞ := ENNReal.ofReal ((d - x) / (d - c))
  let p_d : ℝ≥0∞ := ENNReal.ofReal ((x - c) / (d - c))
  let μ := normalizedRow P a b r
  have hrow_x : row P a b x = μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) x) :=
    row_withDensity_normalized hp hs ha hb hr hxab
  have hrow_c : row P a b c = μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) c) :=
    row_withDensity_normalized hp hs ha hb hr hcab
  have hrow_d : row P a b d = μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) d) :=
    row_withDensity_normalized hp hs ha hb hr hdab
  have hrestart := row_restart_exit hp hs ha hb hac hcd hdb hx
  have hgDc_meas : Measurable (intervalGreenFunction (a : EReal) (b : EReal) c) :=
    (RowComparison.continuous_green a b c).measurable
  have hgDd_meas : Measurable (intervalGreenFunction (a : EReal) (b : EReal) d) :=
    (RowComparison.continuous_green a b d).measurable
  have hdecomp : μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) x) =
      μ.withDensity (intervalGreenFunction (c : EReal) (d : EReal) x)
        + p_c • μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) c)
        + p_d • μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) d) := by
    have hB_meas : Measurable (fun y : ℝ => p_c * intervalGreenFunction (a : EReal) (b : EReal) c y) :=
      measurable_const.mul hgDc_meas
    have hC_meas : Measurable (fun y : ℝ => p_d * intervalGreenFunction (a : EReal) (b : EReal) d y) :=
      measurable_const.mul hgDd_meas
    have hfun : intervalGreenFunction (a : EReal) (b : EReal) x =
        intervalGreenFunction (c : EReal) (d : EReal) x
          + (fun y : ℝ => p_c * intervalGreenFunction (a : EReal) (b : EReal) c y)
          + (fun y : ℝ => p_d * intervalGreenFunction (a : EReal) (b : EReal) d y) := by
      funext y
      exact green_decomposition hac hcd hdb hx
    have hB_eq : (fun y : ℝ => p_c * intervalGreenFunction (a : EReal) (b : EReal) c y) =
        p_c • intervalGreenFunction (a : EReal) (b : EReal) c := by
      funext y; rw [Pi.smul_apply, smul_eq_mul]
    have hC_eq : (fun y : ℝ => p_d * intervalGreenFunction (a : EReal) (b : EReal) d y) =
        p_d • intervalGreenFunction (a : EReal) (b : EReal) d := by
      funext y; rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun, withDensity_add_right _ hC_meas, withDensity_add_right _ hB_meas,
      hB_eq, hC_eq, withDensity_smul _ hgDc_meas, withDensity_smul _ hgDd_meas]
  let CD : Measure ℝ := p_c • row P a b c + p_d • row P a b d
  have hCD_fin : CD Set.univ ≠ ∞ := by
    have hcfin : IsFiniteMeasure (row P a b c) := RowComparison.isFiniteMeasure_row hp ha hb hcab
    have hdfin : IsFiniteMeasure (row P a b d) := RowComparison.isFiniteMeasure_row hp ha hb hdab
    have h1 : (p_c • row P a b c) Set.univ ≠ ∞ := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcfin.measure_univ_lt_top.ne
    have h2 : (p_d • row P a b d) Set.univ ≠ ∞ := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdfin.measure_univ_lt_top.ne
    rw [Measure.add_apply]
    exact ENNReal.add_ne_top.2 ⟨h1, h2⟩
  have hrestart' : row P a b x = row P c d x + CD := by
    dsimp only [CD]
    rw [hrestart, add_assoc]
  have hdecomp' : μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) x) =
      μ.withDensity (intervalGreenFunction (c : EReal) (d : EReal) x) + CD := by
    dsimp only [CD]
    rw [hdecomp, add_assoc, hrow_c, hrow_d]
  have h1 : row P c d x + CD = μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) x) := by
    rw [← hrestart', hrow_x]
  have h2 : μ.withDensity (intervalGreenFunction (c : EReal) (d : EReal) x) + CD =
      μ.withDensity (intervalGreenFunction (a : EReal) (b : EReal) x) := hdecomp'.symm
  exact add_right_cancel_of_finite hCD_fin (h1.trans h2.symm)

/-- The normalized measures on nested intervals agree: restricting the normalized measure of
`(a, b)` to `(c, d)` gives the normalized measure of `(c, d)`. -/
private theorem restrict_eq_normalized (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {a b c d r s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hr : r ∈ Set.Ioo a b) (hs' : s ∈ Set.Ioo c d) :
    (normalizedRow P a b r).restrict (Set.Ioo c d) = normalizedRow P c d s := by
  have hrow := row_eq_of_closure_subset hp hs ha hb hac hcd hdb hr hs'
  have hg_meas : Measurable (intervalGreenFunction (c : EReal) (d : EReal) s) :=
    (RowComparison.continuous_green c d s).measurable
  let f : ℝ → ℝ≥0∞ := fun y =>
    if y ∈ Set.Ioo c d then (intervalGreenFunction (c : EReal) (d : EReal) s y)⁻¹ else 0
  have hf : Measurable f :=
    Measurable.ite isOpen_Ioo.measurableSet hg_meas.inv measurable_const
  exact (calc normalizedRow P c d s
      = (row P c d s).withDensity f := rfl
    _ = ((normalizedRow P a b r).withDensity
          (intervalGreenFunction (c : EReal) (d : EReal) s)).withDensity f := by rw [hrow]
    _ = (normalizedRow P a b r).withDensity
          ((intervalGreenFunction (c : EReal) (d : EReal) s) * f) := by
        rw [withDensity_mul _ hg_meas hf]
    _ = (normalizedRow P a b r).withDensity ((Set.Ioo c d).indicator 1) := by
        refine withDensity_congr_ae (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ Set.Ioo c d
        · simp only [f, ite_eq_left hy, Pi.mul_apply]
          rw [ENNReal.mul_inv_cancel (RowComparison.green_ne_zero hs' hy)
            (RowComparison.green_ne_top c d s y)]
          simp [hy]
        · have hy' : y ∉ Set.Ioo c d := hy
          have hfzero : f y = 0 := by simp only [f, ite_eq_right hy']
          rw [Pi.mul_apply, hfzero, mul_zero]
          exact (Set.indicator_of_notMem hy' (fun _ => (1 : ℝ≥0∞))).symm
    _ = (normalizedRow P a b r).restrict (Set.Ioo c d) :=
        withDensity_indicator_one isOpen_Ioo.measurableSet).symm

/-- Helper for the proof of [kallenberg2021], Theorem 33.9: a regular diffusion on a natural scale
in an interval `I` with interior points admits an interior speed measure `m`. -/
theorem build (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) :
    ∃ m, Interior I P m := by
  have : IsMarkovKernel P := hp.isMarkovKernel
  have hI : I.OrdConnected := hp.toIsDiffusion.ordConnected
  have hne : (interior I).Nonempty := hp.nonempty_interior
  obtain ⟨a, b, hab⟩ := IntervalEnds.exhaust hI hne
  let D : ℕ → Set ℝ := fun n => Set.Ioo (a n) (b n)
  have hD_open : ∀ n, IsOpen (D n) := fun n => isOpen_Ioo
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n => (hD_open n).measurableSet
  have ha_mem_int : ∀ n, a n ∈ interior I := fun n => (hab.1 n).1
  have hb_mem_int : ∀ n, b n ∈ interior I := fun n => (hab.1 n).2.1
  have ha_mem_I : ∀ n, a n ∈ I := fun n => interior_subset (ha_mem_int n)
  have hb_mem_I : ∀ n, b n ∈ I := fun n => interior_subset (hb_mem_int n)
  have hab_lt : ∀ n, a n < b n := fun n => (hab.1 n).2.2.1
  have ha_succ : ∀ n, a (n + 1) < a n := fun n => (hab.1 n).2.2.2.1
  have hb_succ : ∀ n, b n < b (n + 1) := fun n => (hab.1 n).2.2.2.2
  have ha_anti : Antitone a := antitone_nat_of_succ_le (fun n => (ha_succ n).le)
  have hb_mono : Monotone b := monotone_nat_of_le_succ (fun n => (hb_succ n).le)
  have hD_mono : Monotone D := fun m n hmn x hx =>
    ⟨lt_of_le_of_lt (ha_anti hmn) hx.1, lt_of_lt_of_le hx.2 (hb_mono hmn)⟩
  let r : ℕ → ℝ := fun n => (a n + b n) / 2
  have hr : ∀ n, r n ∈ Set.Ioo (a n) (b n) := fun n =>
    ⟨by dsimp only [r]; linarith [hab_lt n], by dsimp only [r]; linarith [hab_lt n]⟩
  let μ : ℕ → Measure ℝ := fun n => normalizedRow P (a n) (b n) (r n)
  let S : ℕ → Set ℝ := fun n => Nat.casesOn n (D 0) (fun k => D (k + 1) \ D k)
  have hS_subset : ∀ n, S n ⊆ D n := by
    intro n
    cases n with
    | zero => exact subset_rfl
    | succ k => exact Set.sdiff_subset
  have hS_meas : ∀ n, MeasurableSet (S n) := by
    intro n
    cases n with
    | zero => exact hD_meas 0
    | succ k => exact (hD_meas (k + 1)).diff (hD_meas k)
  have hS_subset_int : ∀ n, S n ⊆ interior I := by
    intro n x hx
    rw [hab.2]
    exact Set.mem_iUnion.2 ⟨n, hS_subset n hx⟩
  have hS_disjoint : Pairwise (fun m n => Disjoint (S m) (S n)) := by
    intro m n hne
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (show n ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le m) hmn))
      subst hk
      have hmk : m ≤ k := Nat.lt_succ_iff.mp hmn
      refine Set.disjoint_left.2 fun x hx_m hx_n => ?_
      exact hx_n.2 (hD_mono hmk (hS_subset m hx_m))
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (show m ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le n) hnm))
      subst hk
      have hnk : n ≤ k := Nat.lt_succ_iff.mp hnm
      refine Set.disjoint_left.2 fun x hx_m hx_n => ?_
      exact hx_m.2 (hD_mono hnk (hS_subset n hx_n))
  have hiUnion_S : interior I = ⋃ n, S n := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rw [hab.2] at hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      let P : ℕ → Prop := fun j => x ∈ D j
      have hP : ∃ j, P j := ⟨n, hn⟩
      let N := Nat.find hP
      have hN : x ∈ D N := Nat.find_spec hP
      have hmin : ∀ k < N, x ∉ D k := fun k hk => Nat.find_min hP hk
      by_cases hN0 : N = 0
      · rw [hN0] at hN
        exact Set.mem_iUnion.2 ⟨0, hN⟩
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        rw [hk] at hN hmin
        exact Set.mem_iUnion.2 ⟨k + 1, ⟨hN, hmin k (Nat.lt_succ_self k)⟩⟩
    · intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact hS_subset_int n hn
  let m : Measure ℝ := Measure.sum (fun n => (μ n).restrict (S n))
  have hm_restrict_D : ∀ k, m.restrict (D k) = μ k := by
    intro k
    have hterm : ∀ n, ((μ n).restrict (S n)).restrict (D k) =
        if n ≤ k then (μ n).restrict (S n) else 0 := by
      intro n
      rw [Measure.restrict_restrict (hD_meas k)]
      split_ifs with hnk
      · have hsub : S n ⊆ D k := (hS_subset n).trans (hD_mono hnk)
        rw [Set.inter_eq_right.2 hsub]
      · have hkn : k < n := lt_of_not_ge hnk
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
          (show n ≠ 0 from Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) hkn))
        subst hj
        have hkj : k ≤ j := Nat.lt_succ_iff.mp hkn
        have hempty : D k ∩ S (j + 1) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxD hxS
          exact hxS.2 (hD_mono hkj hxD)
        rw [hempty, Measure.restrict_empty]
    have hsum_fin : Measure.sum (fun n => if n ≤ k then (μ n).restrict (S n) else 0) =
        ∑ n ∈ Finset.range (k + 1), (μ n).restrict (S n) := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.sum_apply _ hB, Measure.coe_finsetSum, Finset.sum_apply]
      rw [tsum_eq_sum (s := Finset.range (k + 1))]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [ite_eq_left hnk]
      · intro n hn
        have hnk : ¬ n ≤ k := by
          rw [Finset.mem_range] at hn
          omega
        rw [ite_eq_right hnk]
        simp
    have htel : ∀ j, ∑ n ∈ Finset.range (j + 1), (μ n).restrict (S n) = μ j := by
      intro j
      induction j with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton]
        have h0 : ∀ᵐ x ∂μ 0, x ∈ D 0 := by
          rw [ae_iff]
          exact normalizedRow_support P (a 0) (b 0) (r 0)
        exact Measure.restrict_eq_self_of_ae_mem h0
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        have hcons : (μ (j + 1)).restrict (D j) = μ j :=
          restrict_eq_normalized hp hs (ha_mem_I (j + 1)) (hb_mem_I (j + 1))
            (ha_succ j) (hab_lt j) (hb_succ j) (hr (j + 1)) (hr j)
        have hμ_supp : (μ (j + 1)).restrict (D (j + 1)) = μ (j + 1) := by
          refine Measure.restrict_eq_self_of_ae_mem ?_
          rw [ae_iff]
          exact normalizedRow_support P (a (j + 1)) (b (j + 1)) (r (j + 1))
        have hunion : D j ∪ (D (j + 1) \ D j) = D (j + 1) :=
          Set.union_sdiff_cancel (hD_mono (Nat.le_succ j))
        have hdisj : Disjoint (D j) (D (j + 1) \ D j) := Set.disjoint_sdiff_right
        have htm : MeasurableSet (D (j + 1) \ D j) := (hD_meas (j + 1)).diff (hD_meas j)
        change μ j + (μ (j + 1)).restrict (D (j + 1) \ D j) = μ (j + 1)
        rw [← hcons]
        conv_rhs => rw [← hμ_supp]
        conv_rhs => rw [← hunion]
        rw [Measure.restrict_union hdisj htm]
    dsimp only [m]
    rw [Measure.restrict_sum (fun n => (μ n).restrict (S n)) (hD_meas k)]
    simp_rw [hterm]
    rw [hsum_fin, htel k]
  have hm_interior : m (interior I)ᶜ = 0 := by
    dsimp only [m]
    rw [Measure.sum_apply _ (isOpen_interior.measurableSet.compl)]
    refine ENNReal.tsum_eq_zero.2 fun n => ?_
    rw [Measure.restrict_apply (isOpen_interior.measurableSet.compl)]
    have hempty : (interior I)ᶜ ∩ S n = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hxS
      exact hx (hS_subset_int n hxS)
    rw [hempty, measure_empty]
  have hconv : Convex ℝ (interior I) := hI.convex.interior
  have findN : ∀ (a' b' : ℝ), a' ∈ interior I → b' ∈ interior I → a' < b' →
      ∃ N, Set.Icc a' b' ⊆ D N := by
    intro a' b' ha' hb' hab'
    have hIcc_int : Set.Icc a' b' ⊆ interior I := fun y hy => hconv.ordConnected.out ha' hb' hy
    have hcover : Set.Icc a' b' ⊆ ⋃ n, D n := by
      rw [← hab.2]
      exact hIcc_int
    obtain ⟨F, hF⟩ := (isCompact_Icc (a := a') (b := b')).elim_finite_subcover D hD_open hcover
    refine ⟨F.sup id, fun y hy => ?_⟩
    obtain ⟨n, hnF, hyn⟩ := Set.mem_iUnion₂.1 (hF hy)
    exact hD_mono (Finset.le_sup (f := id) hnF) hyn
  have hrow_eq : ∀ a' ∈ interior I, ∀ b' ∈ interior I, ∀ x ∈ Set.Ioo a' b',
      row P a' b' x = m.withDensity (intervalGreenFunction a' b' x) := by
    intro a' ha' b' hb' x hx
    have hab' : a' < b' := hx.1.trans hx.2
    obtain ⟨N, hIcc_DN⟩ := findN a' b' ha' hb' hab'
    have ha'_DN : a' ∈ D N := hIcc_DN ⟨le_refl a', hab'.le⟩
    have hb'_DN : b' ∈ D N := hIcc_DN ⟨hab'.le, le_refl b'⟩
    have hrowN := row_eq_of_closure_subset hp hs (ha_mem_I N) (hb_mem_I N)
      ha'_DN.1 hab' hb'_DN.2 (hr N) hx
    change row P a' b' x = (μ N).withDensity (intervalGreenFunction (a' : EReal) (b' : EReal) x) at hrowN
    rw [← hm_restrict_D N] at hrowN
    have hind : intervalGreenFunction (a' : EReal) (b' : EReal) x =
        (D N).indicator (intervalGreenFunction (a' : EReal) (b' : EReal) x) := by
      funext y
      by_cases hy : y ∈ D N
      · rw [Set.indicator_of_mem hy]
      · have hy' : y ∉ Set.Ioo a' b' := fun h => hy (hIcc_DN ⟨h.1.le, h.2.le⟩)
        rw [Set.indicator_of_notMem hy, green_eq_zero_of_notMem hx hy']
    calc row P a' b' x
        = (m.restrict (D N)).withDensity (intervalGreenFunction (a' : EReal) (b' : EReal) x) := hrowN
      _ = m.withDensity ((D N).indicator (intervalGreenFunction (a' : EReal) (b' : EReal) x)) :=
          (withDensity_indicator (hD_meas N) _).symm
      _ = m.withDensity (intervalGreenFunction (a' : EReal) (b' : EReal) x) := by rw [← hind]
  have hfinite : ∀ a' ∈ interior I, ∀ b' ∈ interior I, a' < b' → m (Set.Icc a' b') < ∞ := by
    intro a' ha' b' hb' hab'
    obtain ⟨N, hIcc_DN⟩ := findN a' b' ha' hb' hab'
    have ha'_DN : a' ∈ D N := hIcc_DN ⟨le_refl a', hab'.le⟩
    have hb'_DN : b' ∈ D N := hIcc_DN ⟨hab'.le, le_refl b'⟩
    have h1 : m.restrict (D N) (Set.Icc a' b') = m (Set.Icc a' b') := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.2 hIcc_DN]
    rw [← h1, hm_restrict_D N]
    exact normalizedRow_finite_compact hp (ha_mem_I N) (hb_mem_I N) (hr N)
      ha'_DN.1 hab' hb'_DN.2
  have hpos : ∀ a' ∈ interior I, ∀ b' ∈ interior I, a' < b' → 0 < m (Set.Icc a' b') := by
    intro a' ha' b' hb' hab'
    let x : ℝ := (a' + b') / 2
    have hx : x ∈ Set.Ioo a' b' := by
      refine ⟨?_, ?_⟩ <;> dsimp only [x] <;> linarith
    have hrow := hrow_eq a' ha' b' hb' x hx
    by_contra hle
    have hm0 : m (Set.Icc a' b') = 0 := le_antisymm (le_of_not_gt hle) (zero_le)
    have hm_ab0 : m (Set.Ioo a' b') = 0 := measure_mono_null Set.Ioo_subset_Icc_self hm0
    have htot := (total hp hx).1
    have hpos_mean := meanExitTime_pos hp hx
    have hlin : ∫⁻ y, intervalGreenFunction (a' : EReal) (b' : EReal) x y ∂m = 0 := by
      have hinter : ∫⁻ y, intervalGreenFunction (a' : EReal) (b' : EReal) x y ∂m =
          ∫⁻ y in Set.Ioo a' b', intervalGreenFunction (a' : EReal) (b' : EReal) x y ∂m := by
        rw [← lintegral_indicator isOpen_Ioo.measurableSet]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ Set.Ioo a' b'
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, green_eq_zero_of_notMem hx hy]
      rw [hinter, Measure.restrict_eq_zero.2 hm_ab0]
      simp
    have hrow_univ : row P a' b' x Set.univ = 0 := by
      rw [hrow, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hlin]
    rw [htot] at hrow_univ
    exact (ne_of_gt hpos_mean) hrow_univ
  have hbase : SpeedSupport.Base I m := by
    refine ⟨hI, hne, ?_, ?_⟩
    · have hsubset : (closure I)ᶜ ⊆ (interior I)ᶜ := Set.compl_subset_compl.2 (interior_subset.trans subset_closure)
      exact measure_mono_null hsubset hm_interior
    · intro a' ha' b' hb' hab'
      exact ⟨hpos a' ha' b' hb' hab', hfinite a' ha' b' hb' hab'⟩
  exact ⟨m, hbase, hm_interior, hrow_eq⟩

end InteriorSpeed

end Internal.OneDimensionalDiffusions
end Kallenberg
