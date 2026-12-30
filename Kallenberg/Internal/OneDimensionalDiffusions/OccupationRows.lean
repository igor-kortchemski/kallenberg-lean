/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
-- `import all` for the private `firstHitTime_le`
import all Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
-- `import all` for the private `coe_mem_uIcc`
import all Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Killed occupation rows and restart

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {a b x z : ℝ}

namespace OccupationRows

/-- Occupation measure of the diffusion `P` started at `x` before the exit from `(a, b)`: the law of
`X_s` for Lebesgue measure on the times `s` strictly before the first hit of `a` or `b`. -/
noncomputable def row (P : Kernel EReal (ContinuousPath EReal)) (a b x : ℝ) : Measure ℝ :=
  (((P (x : EReal)).prod lebesgueNNReal).restrict
      {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) p.1.1}).map
    (fun p ↦ (p.1.1 p.2).toReal)

/-- Ratio of the Green function of `(a, b)` at `(x, z)` to its diagonal value at `z`: the crossing
probability of the natural-scale diffusion to reach `z` before the exit from `(a, b)`. -/
noncomputable def H (a b x z : ℝ) : ℝ≥0∞ :=
  intervalGreenFunction (a : EReal) (b : EReal) x z / intervalGreenFunction (a : EReal) (b : EReal) z z

/-- The path evaluation at a pair `(w, s)` is measurable after taking the real part. -/
private lemma measurable_map_toReal :
    Measurable fun p : ContinuousPath EReal × ℝ≥0 ↦ (p.1.1 p.2).toReal :=
  measurable_ereal_toReal.comp (TimeValues.joint.comp measurable_swap)

/-- The set of pairs `(w, s)` with `s` before an optional time is measurable. -/
private lemma measurable_set_before {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    MeasurableSet {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1} :=
  measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hτ.measurable'.comp measurable_fst)

/-- The integral over the time before exit, tested against a measurable set, is the integral over
the paths of the time integrals of the indicator. -/
private lemma row_apply [IsMarkovKernel P] {a b x : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    row P a b x B =
      ∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1},
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal ∂P (x : EReal) := by
  classical
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hS : MeasurableSet {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) <
      firstHitTimePair (a : EReal) (b : EReal) p.1.1} :=
    measurable_set_before (HitEvents.hit_pair (a : EReal) (b : EReal))
  have hpre : MeasurableSet ((fun p : ContinuousPath EReal × ℝ≥0 ↦ (p.1.1 p.2).toReal) ⁻¹' B) :=
    measurable_map_toReal hB
  rw [row, Measure.map_apply measurable_map_toReal hB, Measure.restrict_apply hpre]
  have hS' : MeasurableSet ((fun p : ContinuousPath EReal × ℝ≥0 ↦ (p.1.1 p.2).toReal) ⁻¹' B ∩
      {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) <
      firstHitTimePair (a : EReal) (b : EReal) p.1.1}) := hpre.inter hS
  rw [Measure.prod_apply hS']
  refine lintegral_congr fun w ↦ ?_
  have hslice : Prod.mk w ⁻¹' ((fun p : ContinuousPath EReal × ℝ≥0 ↦ (p.1.1 p.2).toReal) ⁻¹' B ∩
      {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) <
      firstHitTimePair (a : EReal) (b : EReal) p.1.1}) =
      {s : ℝ≥0 | (w.1 s).toReal ∈ B} ∩
      {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} := rfl
  rw [hslice]
  have hS_w : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} :=
    measurableSet_lt WithTop.continuous_coe.measurable measurable_const
  have hB_w : MeasurableSet {s : ℝ≥0 | (w.1 s).toReal ∈ B} :=
    hpre.preimage (measurable_prodMk_left (x := w))
  rw [← lintegral_indicator_one (hB_w.inter hS_w), ← lintegral_indicator hS_w]
  refine lintegral_congr fun s ↦ ?_
  by_cases h2 : s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1}
  · by_cases h1 : (w.1 s).toReal ∈ B
    · rw [Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | (w.1 s).toReal ∈ B} ∩
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} from ⟨h1, h2⟩),
        Set.indicator_of_mem h2]
      simp [Set.indicator, h1]
    · rw [Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | (w.1 s).toReal ∈ B} ∩
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} from fun h ↦ h1 h.1),
        Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
  · rw [Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | (w.1 s).toReal ∈ B} ∩
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} from fun h ↦ h2 h.2),
      Set.indicator_of_notMem h2]

/-- For finite endpoints, the Green function is the explicit real formula. -/
private lemma intervalGreenFunction_coe (a b x y : ℝ) :
    intervalGreenFunction (a : EReal) (b : EReal) x y =
      ENNReal.ofReal (2 * (min x y - a) * (b - max x y) / (b - a)) := by
  simp [intervalGreenFunction]

/-- The Green function of a finite interval is measurable in its second variable. -/
private lemma measurable_intervalGreenFunction_coe (a b x : ℝ) :
    Measurable fun y : ℝ => intervalGreenFunction (a : EReal) (b : EReal) x y := by
  have hEq : (fun y : ℝ => intervalGreenFunction (a : EReal) (b : EReal) x y) =
      fun y => ENNReal.ofReal (2 * (min x y - a) * (b - max x y) / (b - a)) := by
    funext y
    exact intervalGreenFunction_coe a b x y
  rw [hEq]
  exact ENNReal.continuous_ofReal.measurable.comp (by fun_prop)

/-- The ratio `H` is the ratio of the two off-diagonal and diagonal Green functions. -/
private lemma H_eq_ofReal_ratio (a b x z : ℝ) (hx : x ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) :
    H a b x z = ENNReal.ofReal (((min x z - a) * (b - max x z)) / ((z - a) * (b - z))) := by
  have hab : a < b := hx.1.trans hx.2
  have haz : 0 < z - a := sub_pos.2 hz.1
  have hzb : 0 < b - z := sub_pos.2 hz.2
  have hba : 0 < b - a := sub_pos.2 hab
  have hDpos : 0 < 2 * (z - a) * (b - z) / (b - a) := by positivity
  rw [H, intervalGreenFunction_coe, intervalGreenFunction_coe]
  simp only [min_self, max_self]
  rw [← ENNReal.ofReal_div_of_pos hDpos]
  congr 1
  field_simp [ne_of_gt haz, ne_of_gt hzb, ne_of_gt hba]

/-- On the left of `z`, `H` is the ratio of the distances to `a`. -/
private lemma H_eq_left (a b x z : ℝ) (hx : x ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) (hxz : x ≤ z) :
    H a b x z = ENNReal.ofReal ((x - a) / (z - a)) := by
  rw [H_eq_ofReal_ratio a b x z hx hz]
  congr 1
  rw [min_eq_left hxz, max_eq_right hxz]
  have hzb : b - z ≠ 0 := sub_ne_zero.2 hz.2.ne'
  have hza : z - a ≠ 0 := sub_ne_zero.2 hz.1.ne'
  field_simp [hzb, hza]

/-- On the right of `z`, `H` is the ratio of the distances to `b`. -/
private lemma H_eq_right (a b x z : ℝ) (hx : x ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) (hzx : z ≤ x) :
    H a b x z = ENNReal.ofReal ((b - x) / (b - z)) := by
  rw [H_eq_ofReal_ratio a b x z hx hz]
  congr 1
  rw [min_eq_right hzx, max_eq_left hzx]
  have hxb : b - x ≠ 0 := sub_ne_zero.2 hx.2.ne'
  have hzb : b - z ≠ 0 := sub_ne_zero.2 hz.2.ne'
  have hza : z - a ≠ 0 := sub_ne_zero.2 hz.1.ne'
  field_simp [hxb, hzb, hza]

/-- At the diagonal, `H` is equal to `1`. -/
private lemma H_self (a b z : ℝ) (hz : z ∈ Set.Ioo a b) : H a b z z = 1 := by
  have hx : z ∈ Set.Ioo a b := hz
  rw [H_eq_ofReal_ratio a b z z hx hz, min_self, max_self]
  have hza : z - a ≠ 0 := sub_ne_zero.2 hz.1.ne'
  have hbz : b - z ≠ 0 := sub_ne_zero.2 hz.2.ne'
  rw [div_self (mul_ne_zero hza hbz)]
  simp

/-- The probability to hit `z` before the exit from `(a, b)` is `H a b x z`. -/
private lemma measure_lt_pair (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) :
    P (x : EReal) {w : ContinuousPath EReal | firstHitTime (z : EReal) w.1 <
      firstHitTimePair (a : EReal) (b : EReal) w.1} = H a b x z := by
  classical
  have hd := hp.toIsDiffusion
  have := hd.isMarkovKernel
  have hI : Set.Icc a b ⊆ I := hd.ordConnected.out ha hb
  have hzI : z ∈ I := hI ⟨hz.1.le, hz.2.le⟩
  have hscale := (Kallenberg.Internal.OneDimensionalDiffusions.isScaleFunction_iff_forall_measure_firstHitTime_lt hp
    monotoneOn_id).1 hs
  rcases lt_trichotomy x z with hxz | hxz | hzx
  · have hEeq : {w : ContinuousPath EReal | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} =ᵐ[P (x : EReal)]
        {w : ContinuousPath EReal | firstHitTime (z : EReal) w.1 < firstHitTime (a : EReal) w.1} := by
      filter_upwards [hd.ae_eval_zero (x : EReal)] with w hw
      refine propext ⟨fun h => lt_of_lt_of_le h (min_le_left _ _), fun h => ?_⟩
      have hσ_lt_top : firstHitTime (z : EReal) w.1 < ⊤ := lt_of_lt_of_le h le_top
      have hσ_le_b : firstHitTime (z : EReal) w.1 ≤ firstHitTime (b : EReal) w.1 := by
        refine HitEvents.cross w ?_
        rw [hw]
        exact coe_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hxz.le, hz.2.le⟩))
      have hσ_lt_b : firstHitTime (z : EReal) w.1 < firstHitTime (b : EReal) w.1 := by
        refine lt_of_le_of_ne hσ_le_b ?_
        intro heq
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hσ_lt_top)
        have hrb : firstHitTime (b : EReal) w.1 = (r : WithTop ℝ≥0) := heq.symm.trans hr.symm
        have hzr : w.1 r = (z : EReal) := ((firstHitTime_eq_coe_iff w.2 (z : EReal) r).1 hr.symm).1
        have hbr : w.1 r = (b : EReal) := ((firstHitTime_eq_coe_iff w.2 (b : EReal) r).1 hrb).1
        exact (EReal.coe_ne_coe_iff.2 hz.2.ne) (hzr.symm.trans hbr)
      exact lt_min_iff.2 ⟨h, hσ_lt_b⟩
    have hreal : (P (x : EReal)).real {w | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} = (x - a) / (z - a) := by
      rw [measureReal_congr hEeq]
      exact hscale a ha z hzI hz.1 x ⟨hx.1.le, hxz.le⟩
    have hfin : P (x : EReal) {w | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal ((P (x : EReal)).real {w | firstHitTime (z : EReal) w.1 <
      firstHitTimePair (a : EReal) (b : EReal) w.1}) = H a b x z
    rw [hreal, H_eq_left a b x z hx hz hxz.le]
  · subst x
    rw [H_self a b z hz]
    have hfull : ∀ᵐ w ∂P (z : EReal), w.1 0 = (z : EReal) ∧ firstHitTime (z : EReal) w.1 = 0 := by
      filter_upwards [hd.ae_eval_zero (z : EReal),
        BoundedExit.ae_firstHitTime_self_eq_zero hd (z : EReal)] with w hw0 hwz
      exact ⟨hw0, hwz⟩
    have hsub : ∀ᵐ w ∂P (z : EReal), w ∈ {w : ContinuousPath EReal | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} := by
      filter_upwards [hfull] with w ⟨hw0, hwz⟩
      rw [hwz]
      refine lt_min_iff.2 ⟨?_, ?_⟩
      · have hne : firstHitTime (a : EReal) w.1 ≠ 0 := by
          intro h0
          have h0a : w.1 0 = (a : EReal) := ((firstHitTime_eq_coe_iff w.2 (a : EReal) 0).1 h0).1
          rw [hw0] at h0a
          exact (EReal.coe_ne_coe_iff.2 hz.1.ne') h0a
        exact lt_of_le_of_ne zero_le hne.symm
      · have hne : firstHitTime (b : EReal) w.1 ≠ 0 := by
          intro h0
          have h0b : w.1 0 = (b : EReal) := ((firstHitTime_eq_coe_iff w.2 (b : EReal) 0).1 h0).1
          rw [hw0] at h0b
          exact (EReal.coe_ne_coe_iff.2 hz.2.ne) h0b
        exact lt_of_le_of_ne zero_le hne.symm
    have hEq : Set.univ =ᵐ[P (z : EReal)] {w | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} := by
      filter_upwards [hsub] with w hw
      exact propext ⟨fun _ => hw, fun _ => trivial⟩
    have hge : (1 : ℝ≥0∞) ≤ P (z : EReal) {w | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} := by
      rw [← measure_congr hEq]
      simp
    exact le_antisymm prob_le_one hge
  · have hEeq : {w : ContinuousPath EReal | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} =ᵐ[P (x : EReal)]
        {w : ContinuousPath EReal | firstHitTime (z : EReal) w.1 < firstHitTime (b : EReal) w.1} := by
      filter_upwards [hd.ae_eval_zero (x : EReal)] with w hw
      refine propext ⟨fun h => lt_of_lt_of_le h (min_le_right _ _), fun h => ?_⟩
      have hσ_lt_top : firstHitTime (z : EReal) w.1 < ⊤ := lt_of_lt_of_le h le_top
      have hσ_le_a : firstHitTime (z : EReal) w.1 ≤ firstHitTime (a : EReal) w.1 := by
        refine HitEvents.cross w ?_
        rw [hw]
        exact coe_mem_uIcc (Set.mem_uIcc.2 (Or.inr ⟨hz.1.le, hzx.le⟩))
      have hσ_lt_a : firstHitTime (z : EReal) w.1 < firstHitTime (a : EReal) w.1 := by
        refine lt_of_le_of_ne hσ_le_a ?_
        intro heq
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hσ_lt_top)
        have hra : firstHitTime (a : EReal) w.1 = (r : WithTop ℝ≥0) := heq.symm.trans hr.symm
        have hzr : w.1 r = (z : EReal) := ((firstHitTime_eq_coe_iff w.2 (z : EReal) r).1 hr.symm).1
        have har : w.1 r = (a : EReal) := ((firstHitTime_eq_coe_iff w.2 (a : EReal) r).1 hra).1
        exact (EReal.coe_ne_coe_iff.2 hz.1.ne') (hzr.symm.trans har)
      exact lt_min_iff.2 ⟨hσ_lt_a, h⟩
    have hadd := CrossingLaw.measureReal_firstHitTime_lt_add hp hzI hb hz.2.ne
      (Set.mem_uIcc.2 (Or.inl ⟨hzx.le, hx.2.le⟩))
    have hreal' : (P (x : EReal)).real {w | firstHitTime (z : EReal) w.1 <
        firstHitTime (b : EReal) w.1} = (b - x) / (b - z) := by
      have hzb_ne : b - z ≠ 0 := sub_ne_zero.2 hz.2.ne'
      have h1 : (P (x : EReal)).real {w | firstHitTime (b : EReal) w.1 <
          firstHitTime (z : EReal) w.1} = (x - z) / (b - z) := by
        simpa using hscale z hzI b hb hz.2 x ⟨hzx.le, hx.2.le⟩
      have h2 : (P (x : EReal)).real {w | firstHitTime (z : EReal) w.1 <
          firstHitTime (b : EReal) w.1} = 1 - (x - z) / (b - z) := by linarith
      rw [h2]
      field_simp [hzb_ne]
      ring
    have hreal : (P (x : EReal)).real {w | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} = (b - x) / (b - z) := by
      rw [measureReal_congr hEeq]
      exact hreal'
    have hfin : P (x : EReal) {w | firstHitTime (z : EReal) w.1 <
        firstHitTimePair (a : EReal) (b : EReal) w.1} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal ((P (x : EReal)).real {w | firstHitTime (z : EReal) w.1 <
      firstHitTimePair (a : EReal) (b : EReal) w.1}) = H a b x z
    rw [hreal, H_eq_right a b x z hx hz hzx.le]

/-- The total mass of the occupation measure before exit is the mean exit time, and the occupation
measure is carried by the open interval. -/
theorem total (hp : IsRegularDiffusion I P) (hx : x ∈ Set.Ioo a b) :
    row P a b x Set.univ = meanExitTime P a b x ∧ row P a b x (Set.Ioo a b)ᶜ = 0 := by
  have hd := hp.toIsDiffusion
  have := hd.isMarkovKernel
  constructor
  · rw [row_apply MeasurableSet.univ, meanExitTime]
    refine lintegral_congr fun w ↦ ?_
    have hS_w : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} :=
      measurableSet_lt WithTop.continuous_coe.measurable measurable_const
    have h1 : ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1},
        Set.univ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal =
        lebesgueNNReal {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} := by
      rw [← setLIntegral_one (μ := lebesgueNNReal) _]
      refine setLIntegral_congr_fun hS_w fun s _ ↦ ?_
      simp
    rw [h1, Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
  · rw [row_apply (measurableSet_Ioo (a := a) (b := b)).compl]
    have h0 : ∀ᵐ w ∂P (x : EReal), ∀ s : ℝ≥0, (s : WithTop ℝ≥0) <
        firstHitTimePair (a : EReal) (b : EReal) w.1 → (w.1 s).toReal ∈ Set.Ioo a b := by
      filter_upwards [hd.ae_eval_zero (x : EReal)] with w hw s hs
      have hw' : w.1 0 ∈ Set.Icc (a : EReal) (b : EReal) := by
        rw [hw]
        exact ⟨EReal.coe_le_coe_iff.mpr hx.1.le, EReal.coe_le_coe_iff.mpr hx.2.le⟩
      have hinside := HitEvents.inside w hw' hs
      have hcoe : (((w.1 s).toReal : ℝ) : EReal) = w.1 s :=
        EReal.coe_toReal (ne_top_of_lt hinside.2) (ne_bot_of_gt hinside.1)
      rw [← hcoe] at hinside
      exact ⟨EReal.coe_lt_coe_iff.1 hinside.1, EReal.coe_lt_coe_iff.1 hinside.2⟩
    have hinner : ∀ᵐ w ∂P (x : EReal),
        ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1},
          (Set.Ioo a b)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal = 0 := by
      filter_upwards [h0] with w hw
      have hS_w : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1} :=
        measurableSet_lt WithTop.continuous_coe.measurable measurable_const
      refine setLIntegral_eq_zero hS_w fun s hs ↦ ?_
      have hmem := hw s hs
      simp [Set.indicator, hmem]
    calc ∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1},
          (Set.Ioo a b)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal ∂P (x : EReal)
        = ∫⁻ w, (0 : ℝ≥0∞) ∂P (x : EReal) := lintegral_congr_ae hinner
      _ = 0 := by simp

/-- The intervals `(a, b]` and `[a, b)` coincide modulo the two endpoints, which are null for
Lebesgue measure. -/
private lemma ae_eq_Ioc_Ico (a b : ℝ≥0) : Set.Ioc a b =ᵐ[lebesgueNNReal] Set.Ico a b :=
  (MeasureTheory.Ico_ae_eq_Ioc' (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton a)
    (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton b)).symm

/-- Translation on the interval `(r, r + t]`. -/
private lemma lintegral_Ioc_add_eq {F : ℝ≥0 → ℝ≥0∞} (r t : ℝ≥0) :
    ∫⁻ s in Set.Ioc r (r + t), F s ∂lebesgueNNReal = ∫⁻ u in Set.Ioc 0 t, F (r + u) ∂lebesgueNNReal := by
  have h := Kallenberg.Internal.StochasticEquations.lintegral_lebesgueNNReal_Ioc_add F r 0 t
  simpa only [add_zero] using h

/-- The occupation after the first hit of `z` before the exit from `(a, b)` is the crossing
probability `H a b x z` times the occupation measure started at `z`. -/
private lemma post_eq (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 ∧
        firstHitTime (z : EReal) w.1 ≤ (s : WithTop ℝ≥0)},
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal ∂P (x : EReal))
      = H a b x z * row P a b z B := by
  classical
  have hd := hp.toIsDiffusion
  have := hd.isMarkovKernel
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let τ : ContinuousPath EReal → WithTop ℝ≥0 := fun w ↦ firstHitTimePair (a : EReal) (b : EReal) w.1
  let σ : ContinuousPath EReal → WithTop ℝ≥0 := fun w ↦ firstHitTime (z : EReal) w.1
  let F : ContinuousPath EReal × ℝ≥0 → ℝ≥0∞ := fun p ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.1 p.2).toReal
  have hF : Measurable F := by
    have hind : Measurable fun y : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
      measurable_const.indicator hB
    exact hind.comp measurable_map_toReal
  have hU : MeasurableSet {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1} :=
    measurable_set_before (HitEvents.hit_pair (a : EReal) (b : EReal))
  let g : ContinuousPath EReal → ℝ≥0∞ := fun v ↦
    ∫⁻ u : ℝ≥0, {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1}.indicator F (v, u) ∂lebesgueNNReal
  have hg : Measurable g := (hF.indicator hU).lintegral_prod_right'
  have hg_eq (v : ContinuousPath EReal) :
      g v = ∫⁻ u in {u : ℝ≥0 | (u : WithTop ℝ≥0) < τ v}, F (v, u) ∂lebesgueNNReal := by
    rw [← lintegral_indicator (measurableSet_lt WithTop.continuous_coe.measurable measurable_const)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : (u : WithTop ℝ≥0) < τ v
    · rw [Set.indicator_of_mem (show (v, u) ∈ {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1} from hu),
        Set.indicator_of_mem (show u ∈ {u : ℝ≥0 | (u : WithTop ℝ≥0) < τ v} from hu)]
    · rw [Set.indicator_of_notMem (show (v, u) ∉ {p : ContinuousPath EReal × ℝ≥0 | (p.2 : WithTop ℝ≥0) < τ p.1} from hu),
        Set.indicator_of_notMem (show u ∉ {u : ℝ≥0 | (u : WithTop ℝ≥0) < τ v} from hu)]
  have hg_row : ∫⁻ v, g v ∂P (z : EReal) = row P a b z B := by
    rw [row_apply (a := a) (b := b) (x := z) hB]
    refine lintegral_congr fun v ↦ hg_eq v
  let E : Set (ContinuousPath EReal) := {w | σ w < τ w}
  have hσ_stop : IsStoppingTime (Filtration.pathRightCont Continuous) σ := HitEvents.hit (z : EReal)
  have hτ_stop : IsStoppingTime (Filtration.pathRightCont Continuous) τ := HitEvents.hit_pair (a : EReal) (b : EReal)
  have hE_amb : MeasurableSet[hσ_stop.ambientSpace] E := by
    have h1 := Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hσ_stop _
      (IsStoppingTime.measurableSet_stopping_time_le hτ_stop hσ_stop).compl
    convert h1 using 1
    ext w
    simp [E, τ, σ]
  have hE_meas : MeasurableSet E := hE_amb.1
  have hinner : ∀ᵐ w ∂P (x : EReal),
      ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)}, F (w, s) ∂lebesgueNNReal
      = E.indicator (fun w ↦ g (w.shift ((σ w).untopD 0))) w := by
    have hτ_lt_top : ∀ᵐ w ∂P (x : EReal), τ w < ⊤ := by
      filter_upwards [CrossingLaw.ae_firstHitTimePair_lt_top hp ha hb (by rw [Set.uIcc_of_le (hx.1.le.trans hx.2.le)]; exact ⟨hx.1.le, hx.2.le⟩)] with w hw
      exact hw
    filter_upwards [hτ_lt_top] with w hw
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
        rw [Set.mem_ofPred_eq, Set.mem_Ico, ← hr, ← hT, WithTop.coe_lt_coe, WithTop.coe_le_coe]
        exact and_comm
      rw [hSet, setLIntegral_congr (ae_eq_Ioc_Ico r T).symm]
      have hT_eq : r + (T - r) = T := add_tsub_cancel_of_le hrT
      have hIoc : Set.Ioc r T = Set.Ioc r (r + (T - r)) := by rw [hT_eq]
      rw [hIoc, lintegral_Ioc_add_eq r (T - r)]
      have hle : (r : WithTop ℝ≥0) ≤ τ w := by rw [hr]; exact hσ_lt.le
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
          exact ⟨fun h => ⟨(zero_le : (0 : ℝ≥0) ≤ u), h⟩, fun h => h.2⟩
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
      rw [lintegral_congr fun u ↦ hFshift u]
    · have hEw' : τ w ≤ σ w := not_lt.1 hEw
      have hempty : {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact (not_lt_of_ge hEw') (h2.trans_lt h1)
      rw [hempty, Set.indicator_of_notMem hEw]
      simp
  have hpost : (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
      F (w, s) ∂lebesgueNNReal ∂P (x : EReal))
      = ∫⁻ w, E.indicator (fun w ↦ g (w.shift ((σ w).untopD 0))) w ∂P (x : EReal) :=
    lintegral_congr_ae hinner
  have hrestart : ∫⁻ w in E, g (w.shift ((σ w).untopD 0)) ∂P (x : EReal)
      = P (x : EReal) E * ∫⁻ v, g v ∂P (z : EReal) := by
    have hE_fin : ∀ w ∈ E, σ w ≠ ⊤ := fun w hw ↦ ne_top_of_lt (hw.trans_le le_top)
    have h1 := Restart.restart hd (x : EReal) hσ_stop hE_amb hE_fin hg
    rw [h1]
    have hstate : ∀ w ∈ E, w.1 ((σ w).untopD 0) = (z : EReal) := by
      intro w hw
      have hfin : σ w ≠ ⊤ := ne_top_of_lt (hw.trans_le le_top)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin
      have hr' : σ w = (r : WithTop ℝ≥0) := hr.symm
      rw [hr', WithTop.untopD_coe]
      exact ((firstHitTime_eq_coe_iff w.2 (z : EReal) r).1 hr').1
    calc ∫⁻ w in E, ∫⁻ v, g v ∂P (w.1 ((σ w).untopD 0)) ∂P (x : EReal)
        = ∫⁻ w in E, ∫⁻ v, g v ∂P (z : EReal) ∂P (x : EReal) := by
          refine setLIntegral_congr_fun hE_meas fun w hw ↦ ?_
          rw [hstate w hw]
      _ = P (x : EReal) E * ∫⁻ v, g v ∂P (z : EReal) := by
          rw [setLIntegral_const, mul_comm]
  calc ∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
        F (w, s) ∂lebesgueNNReal ∂P (x : EReal)
      = ∫⁻ w, E.indicator (fun w ↦ g (w.shift ((σ w).untopD 0))) w ∂P (x : EReal) := hpost
    _ = ∫⁻ w in E, g (w.shift ((σ w).untopD 0)) ∂P (x : EReal) :=
        lintegral_indicator hE_meas _
    _ = P (x : EReal) E * ∫⁻ v, g v ∂P (z : EReal) := hrestart
    _ = H a b x z * row P a b z B := by rw [measure_lt_pair hp hs ha hb hx hz, hg_row]

/-- The occupation measure before exit splits into the occupation before the first hit of `z` and
the occupation after it. -/
private lemma row_split (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    (ha : a ∈ I) (hb : b ∈ I) (hx : x ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b)
    {B : Set ℝ} (hB : MeasurableSet B) :
    row P a b x B =
      (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 ∧
          (s : WithTop ℝ≥0) < firstHitTime (z : EReal) w.1},
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal ∂P (x : EReal)) +
      H a b x z * row P a b z B := by
  classical
  have hd := hp.toIsDiffusion
  have := hd.isMarkovKernel
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let τ : ContinuousPath EReal → WithTop ℝ≥0 := fun w ↦ firstHitTimePair (a : EReal) (b : EReal) w.1
  let σ : ContinuousPath EReal → WithTop ℝ≥0 := fun w ↦ firstHitTime (z : EReal) w.1
  let F : ContinuousPath EReal × ℝ≥0 → ℝ≥0∞ := fun p ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1.1 p.2).toReal
  have hF : Measurable F := by
    have hind : Measurable fun y : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) y :=
      measurable_const.indicator hB
    exact hind.comp measurable_map_toReal
  have hτ_meas : Measurable τ := (HitEvents.hit_pair (a : EReal) (b : EReal)).measurable'
  have hσ_meas : Measurable σ := (HitEvents.hit (z : EReal)).measurable'
  let S_pre : Set (ContinuousPath EReal × ℝ≥0) :=
    {p | (p.2 : WithTop ℝ≥0) < τ p.1 ∧ (p.2 : WithTop ℝ≥0) < σ p.1}
  let S_post : Set (ContinuousPath EReal × ℝ≥0) :=
    {p | (p.2 : WithTop ℝ≥0) < τ p.1 ∧ σ p.1 ≤ (p.2 : WithTop ℝ≥0)}
  have hS_pre : MeasurableSet S_pre :=
    (measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hτ_meas.comp measurable_fst)).inter
      (measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hσ_meas.comp measurable_fst))
  have hS_post : MeasurableSet S_post :=
    (measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (hτ_meas.comp measurable_fst)).inter
      (measurableSet_le (hσ_meas.comp measurable_fst) (WithTop.continuous_coe.measurable.comp measurable_snd))
  have hpre_ind_meas : Measurable fun w ↦ ∫⁻ s, S_pre.indicator F (w, s) ∂lebesgueNNReal :=
    (hF.indicator hS_pre).lintegral_prod_right'
  have hpre_ind (w : ContinuousPath EReal) :
      (∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
        F (w, s) ∂lebesgueNNReal) =
      ∫⁻ s, S_pre.indicator F (w, s) ∂lebesgueNNReal := by
    have hS : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w} :=
      (measurableSet_lt WithTop.continuous_coe.measurable measurable_const).inter
        (measurableSet_lt WithTop.continuous_coe.measurable measurable_const)
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w
    · rw [Set.indicator_of_mem (show (w, s) ∈ S_pre from hs),
        Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w} from hs)]
    · rw [Set.indicator_of_notMem (show (w, s) ∉ S_pre from hs),
        Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w} from hs)]
  have hpre_fun_eq : (fun w ↦ ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
        F (w, s) ∂lebesgueNNReal) =
      (fun w ↦ ∫⁻ s, S_pre.indicator F (w, s) ∂lebesgueNNReal) :=
    funext fun w ↦ hpre_ind w
  have hpre_fun_meas : Measurable fun w ↦
      ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
        F (w, s) ∂lebesgueNNReal := by
    rw [hpre_fun_eq]
    exact hpre_ind_meas
  have hinner (w : ContinuousPath EReal) :
      ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, F (w, s) ∂lebesgueNNReal =
      (∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ (s : WithTop ℝ≥0) < σ w},
        F (w, s) ∂lebesgueNNReal) +
      (∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
        F (w, s) ∂lebesgueNNReal) := by
    have hS_w : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w} :=
      measurableSet_lt WithTop.continuous_coe.measurable measurable_const
    have hBpost_w : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)} :=
      hS_w.inter (measurableSet_le measurable_const WithTop.continuous_coe.measurable)
    have h := lintegral_inter_add_sdiff (μ := lebesgueNNReal) (f := fun s ↦ F (w, s))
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
  have hpost_val : (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w ∧ σ w ≤ (s : WithTop ℝ≥0)},
      F (w, s) ∂lebesgueNNReal ∂P (x : EReal)) = H a b x z * row P a b z B := by
    simpa only [τ, σ, F] using post_eq hp hs ha hb hx hz hB
  rw [row_apply (a := a) (b := b) (x := x) hB]
  rw [lintegral_congr hinner]
  rw [← hpost_val, lintegral_add_left hpre_fun_meas]

/-- For a natural-scale diffusion, the occupation measure of a set separated from the starting point
by `z` equals the crossing probability times the occupation measure started at `z`. -/
theorem beyond (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) {B : Set ℝ} (hz : z ∈ Set.Ioo a b) (hB : MeasurableSet B)
    (hsep : ∀ y ∈ B, z ∈ Set.uIcc x y) :
    row P a b x B = H a b x z * row P a b z B := by
  classical
  have hd := hp.toIsDiffusion
  have := hd.isMarkovKernel
  rw [row_split hp hs ha hb hx hz hB]
  have h0 : ∀ᵐ w ∂P (x : EReal), ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 →
      (s : WithTop ℝ≥0) < firstHitTime (z : EReal) w.1 →
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal = 0 := by
    filter_upwards [hd.ae_eval_zero (x : EReal)] with w hw0 s hsτ hsσ
    have hw' : w.1 0 ∈ Set.Icc (a : EReal) (b : EReal) := by
      rw [hw0]
      exact ⟨EReal.coe_le_coe_iff.mpr hx.1.le, EReal.coe_le_coe_iff.mpr hx.2.le⟩
    have hinside := HitEvents.inside w hw' hsτ
    have hcoe : (((w.1 s).toReal : ℝ) : EReal) = w.1 s :=
      EReal.coe_toReal (ne_top_of_lt hinside.2) (ne_bot_of_gt hinside.1)
    have hnotmem : (w.1 s).toReal ∉ B := by
      intro hmemB
      have hsep' := hsep ((w.1 s).toReal) hmemB
      have hcoeuIcc : (z : EReal) ∈ Set.uIcc (x : EReal) (w.1 s) := by
        have h := coe_mem_uIcc hsep'
        rwa [hcoe] at h
      have hcross : firstHitTime (z : EReal) w.1 ≤ firstHitTime (w.1 s) w.1 := by
        refine HitEvents.cross w ?_
        rwa [hw0]
      have hle : firstHitTime (w.1 s) w.1 ≤ s := HitEvents.firstHitTime_le rfl
      exact (not_lt_of_ge (hcross.trans hle)) hsσ
    simp [Set.indicator, hnotmem]
  have hinner : ∀ᵐ w ∂P (x : EReal),
      ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 ∧
        (s : WithTop ℝ≥0) < firstHitTime (z : EReal) w.1},
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal = 0 := by
    filter_upwards [h0] with w hw
    have hS : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 ∧
        (s : WithTop ℝ≥0) < firstHitTime (z : EReal) w.1} :=
      (measurableSet_lt WithTop.continuous_coe.measurable measurable_const).inter
        (measurableSet_lt WithTop.continuous_coe.measurable measurable_const)
    refine setLIntegral_eq_zero hS fun s hs ↦ ?_
    simpa using hw s hs.1 hs.2
  have hpre : (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 ∧
      (s : WithTop ℝ≥0) < firstHitTime (z : EReal) w.1},
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal ∂P (x : EReal)) = 0 := by
    calc ∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 ∧
          (s : WithTop ℝ≥0) < firstHitTime (z : EReal) w.1},
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal ∂P (x : EReal)
        = ∫⁻ w, (0 : ℝ≥0∞) ∂P (x : EReal) := lintegral_congr_ae hinner
      _ = 0 := by simp
  rw [hpre, zero_add]

/-- The occupation measure from `x` dominates the crossing probability times the occupation measure
started at `z`. -/
theorem compare (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (ha : a ∈ I) (hb : b ∈ I)
    (hx : x ∈ Set.Ioo a b) (hz : z ∈ Set.Ioo a b) :
    H a b x z • row P a b z ≤ row P a b x := by
  rw [Measure.le_iff]
  intro B hB
  have hle : row P a b x B = (∫⁻ w, ∫⁻ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < firstHitTimePair (a : EReal) (b : EReal) w.1 ∧
      (s : WithTop ℝ≥0) < firstHitTime (z : EReal) w.1},
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w.1 s).toReal ∂lebesgueNNReal ∂P (x : EReal)) +
      H a b x z * row P a b z B := row_split hp hs ha hb hx hz hB
  rw [hle, Measure.smul_apply, smul_eq_mul]
  exact le_add_self

end OccupationRows

end Internal.OneDimensionalDiffusions
end Kallenberg
