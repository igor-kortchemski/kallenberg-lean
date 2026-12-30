/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.InteriorSpeed
-- `import all` for the private `intervalGreenFunction_coe`
import all Kallenberg.Internal.OneDimensionalDiffusions.OccupationRows
-- `import all` for the private `green_eq_zero_of_notMem`
import all Kallenberg.Internal.OneDimensionalDiffusions.InteriorSpeed
public import Kallenberg.Internal.OneDimensionalDiffusions.EndpointMeans
-- `import all` for the private `interior_gt_of_left_boundary`, `interior_lt_of_right_boundary`
import all Kallenberg.Internal.OneDimensionalDiffusions.EndpointMeans
import Kallenberg.Internal.OneDimensionalDiffusions.BoundedExit
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
-- `import all` for the private `coe_mem_uIcc`
import all Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.ReflectPassage
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Feller.MeanEscapeTime
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Auxiliary results: Determine the holding mass by descent

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`: the mean
passage times from a reflecting end are given by the interior speed measure and by one more
constant, the mass at the end. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open InteriorSpeed

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {m : Measure ℝ} {a b e : ℝ}

namespace ReflectingMass

/-- The mean passage time to `b`, from the state `x`. -/
private noncomputable def passageMean (P : Kernel EReal (ContinuousPath EReal)) (b : ℝ) (x : EReal) : ℝ≥0∞ :=
  ∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P x

/-! ### The restart -/

/-- Restarting at an optional time which is almost surely finite and at most the passage time to
`b`. -/
private lemma passageMean_restart (h : IsDiffusion I P) (x : EReal) {σ : ContinuousPath EReal → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ) (hf : ∀ᵐ w ∂P x, σ w < ⊤)
    (hle : ∀ᵐ w ∂P x, σ w ≤ firstHitTime (b : EReal) w.1) :
    passageMean P b x = (∫⁻ w, timeToENNReal (σ w) ∂P x) + ∫⁻ w, passageMean P b (w.1 ((σ w).untopD 0)) ∂P x := by
  have hg : Measurable fun w : ContinuousPath EReal ↦ timeToENNReal (firstHitTime (b : EReal) w.1) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t ↦ (HitEvents.hit (b : EReal)).measurable' measurableSet_Ioi
  have hσm : Measurable fun w ↦ timeToENNReal (σ w) :=
    Internal.Feller.measurable_timeToENNReal_comp fun t ↦ hσ.measurable' measurableSet_Ioi
  have hF : MeasurableSet[hσ.ambientSpace] {w | σ w ≠ ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hσ (measurableSet_singleton ⊤).compl
  have hr := Restart.restart h x hσ hF (fun w hw ↦ hw) hg
  have hae : ∀ᵐ w ∂P x, w ∈ {w | σ w ≠ ⊤} := hf.mono fun w hw ↦ hw.ne
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hr
  unfold passageMean
  rw [← hr, ← lintegral_add_left hσm]
  refine lintegral_congr_ae ?_
  filter_upwards [hf, hle] with w hw hw'
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hw.ne
  rw [← hs] at hw' ⊢
  rw [HitEvents.residual w (b : EReal) s hw', TimeValues.add, WithTop.untopD_coe]

/-- The mean passage time to a state from this state is zero. -/
private lemma passageMean_self (h : IsDiffusion I P) (b : ℝ) : passageMean P b (b : EReal) = 0 := by
  have h1 : (fun w : ContinuousPath EReal ↦ timeToENNReal (firstHitTime (b : EReal) w.1)) =ᵐ[P (b : EReal)] fun _ ↦ 0 := by
    filter_upwards [BoundedExit.ae_firstHitTime_self_eq_zero h (b : EReal)] with w hw
    rw [hw]
    rfl
  rw [passageMean, lintegral_congr_ae h1, lintegral_zero]

/-! ### Distances to the end -/

/-- The distances to the end `e` of a point strictly between `e` and `b`. -/
private lemma abs_of_mem_uIoo (h : a ∈ Set.uIoo e b) : 0 < |a - e| ∧ |a - e| < |b - e| ∧ |b - a| = |b - e| - |a - e| := by
  rcases le_total e b with heb | hbe
  · rw [Set.uIoo_of_le heb] at h
    rw [abs_of_pos (sub_pos.2 h.1), abs_of_pos (sub_pos.2 (h.1.trans h.2)), abs_of_pos (sub_pos.2 h.2)]
    refine ⟨sub_pos.2 h.1, ?_, by ring⟩
    linarith [h.2]
  · rw [Set.uIoo_of_ge hbe] at h
    rw [abs_of_neg (sub_neg.2 h.2), abs_of_neg (sub_neg.2 (h.1.trans h.2)), abs_of_neg (sub_neg.2 h.1)]
    refine ⟨by linarith [h.2], ?_, by ring⟩
    linarith [h.1]

/-- Of two interior points, the one closer to the end `e` lies between `e` and the other one. -/
private lemma mem_uIoo_of_abs_lt (hp : IsRegularDiffusion I P) (he : e ∈ I \ interior I) (ha : a ∈ interior I) (hb : b ∈ interior I)
    (h : |a - e| < |b - e|) : a ∈ Set.uIoo e b := by
  have hne : e ≠ b := fun h' ↦ he.2 (h' ▸ hb)
  rcases lt_or_gt_of_ne hne with heb | hbe
  · have hea := EndpointMeans.interior_gt_of_left_boundary hp he hb heb a ha
    rw [abs_of_pos (sub_pos.2 hea), abs_of_pos (sub_pos.2 heb)] at h
    rw [Set.uIoo_of_le heb.le]
    exact ⟨hea, by linarith⟩
  · have hae := EndpointMeans.interior_lt_of_right_boundary hp he hb hbe a ha
    rw [abs_of_neg (sub_neg.2 hae), abs_of_neg (sub_neg.2 hbe)] at h
    rw [Set.uIoo_of_ge hbe.le]
    exact ⟨by linarith, hae⟩

/-! ### The exit from the segment -/

/-- The quotient of the Green function of the segment with ends `e` and `b`, started at `a`, by the
distance from `a` to `e`. -/
private noncomputable def weight (e b a : ℝ) : ℝ → ℝ≥0∞ :=
  (Set.uIoo e b).indicator fun y ↦ ENNReal.ofReal (2 * (min 1 (|y - e| / |a - e|) - |y - e| / |b - e|))

/-- The weight is measurable. -/
private lemma measurable_weight (e b a : ℝ) : Measurable (weight e b a) :=
  (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).indicator measurableSet_Ioo

/-- The Green function of the segment, in terms of the weight, if the end is on the left. -/
private lemma green_eq_left (ha : a ∈ Set.Ioo e b) (y : ℝ) :
    intervalGreenFunction (e : EReal) (b : EReal) a y = ENNReal.ofReal |a - e| * weight e b a y := by
  have heb : e < b := ha.1.trans ha.2
  have h1 : 0 < a - e := sub_pos.2 ha.1
  have h2 : 0 < b - e := sub_pos.2 heb
  rw [weight, Set.uIoo_of_le heb.le]
  by_cases hy : y ∈ Set.Ioo e b
  · have h3 : 0 < y - e := sub_pos.2 hy.1
    rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (abs_nonneg _), OccupationRows.intervalGreenFunction_coe, abs_of_pos h1, abs_of_pos h2, abs_of_pos h3]
    congr 1
    rcases le_total y a with hya | hay
    · rw [min_eq_right hya, max_eq_left hya, min_eq_right ((div_le_one h1).2 (by linarith))]
      field_simp
      ring
    · rw [min_eq_left hay, max_eq_right hay, min_eq_left ((one_le_div h1).2 (by linarith))]
      field_simp
      ring
  · rw [Set.indicator_of_notMem hy, mul_zero, green_eq_zero_of_notMem ha hy]

/-- The Green function of the segment, in terms of the weight, if the end is on the right. -/
private lemma green_eq_right (ha : a ∈ Set.Ioo b e) (y : ℝ) :
    intervalGreenFunction (b : EReal) (e : EReal) a y = ENNReal.ofReal |a - e| * weight e b a y := by
  have hbe : b < e := ha.1.trans ha.2
  have h1 : 0 < e - a := sub_pos.2 ha.2
  have h2 : 0 < e - b := sub_pos.2 hbe
  rw [weight, Set.uIoo_of_ge hbe.le]
  by_cases hy : y ∈ Set.Ioo b e
  · have h3 : 0 < e - y := sub_pos.2 hy.2
    rw [Set.indicator_of_mem hy, ← ENNReal.ofReal_mul (abs_nonneg _), OccupationRows.intervalGreenFunction_coe, abs_sub_comm a e, abs_sub_comm b e,
      abs_sub_comm y e, abs_of_pos h1, abs_of_pos h2, abs_of_pos h3]
    congr 1
    rcases le_total y a with hya | hay
    · rw [min_eq_right hya, max_eq_left hya, min_eq_left ((one_le_div h1).2 (by linarith))]
      field_simp
      ring
    · rw [min_eq_left hay, max_eq_right hay, min_eq_right ((div_le_one h1).2 (by linarith))]
      field_simp
      ring
  · rw [Set.indicator_of_notMem hy, mul_zero, green_eq_zero_of_notMem ha hy]

/-- The mean exit time from the segment with ends `e` and `b`, in terms of the weight. -/
private lemma lintegral_firstHitTimePair (hp : IsRegularDiffusion I P) (hm : Interior I P m) (he : e ∈ I) (hb : b ∈ I)
    (ha : a ∈ Set.uIoo e b) :
    ∫⁻ w, timeToENNReal (firstHitTimePair (e : EReal) (b : EReal) w.1) ∂P (a : EReal) = ENNReal.ofReal |a - e| * ∫⁻ y, weight e b a y ∂m := by
  rw [← lintegral_const_mul _ (measurable_weight e b a)]
  rcases le_total e b with heb | hbe
  · rw [Set.uIoo_of_le heb] at ha
    simp only [← green_eq_left ha]
    exact Internal.OneDimensionalDiffusions.meanExitTime_eq_lintegral_intervalGreenFunction_of_mem_Icc hp hm he hb (Set.Ioo_subset_Icc_self ha)
  · rw [Set.uIoo_of_ge hbe] at ha
    simp only [← green_eq_right ha, firstHitTimePair, min_comm (firstHitTime (e : EReal) _)]
    exact Internal.OneDimensionalDiffusions.meanExitTime_eq_lintegral_intervalGreenFunction_of_mem_Icc hp hm hb he (Set.Ioo_subset_Icc_self ha)

/-- The probability to reach the end `e` before `b`, on a natural scale. -/
private lemma measureReal_lt (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (he : e ∈ I) (hb : b ∈ I) (ha : a ∈ Set.uIoo e b) :
    (P (a : EReal)).real {w | firstHitTime (e : EReal) w.1 < firstHitTime (b : EReal) w.1} = |b - a| / |b - e| := by
  have ha' := Set.uIoo_subset_uIcc_self ha
  rcases le_total e b with heb | hbe
  · rw [Set.uIoo_of_le heb] at ha
    have hlt : e < b := ha.1.trans ha.2
    have h1 := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hs he hb hlt (Set.Ioo_subset_Icc_self ha)
    have h2 := CrossingLaw.measureReal_firstHitTime_lt_add hp he hb hlt.ne ha'
    have h3 : b - e ≠ 0 := (sub_pos.2 hlt).ne'
    simp only [id_eq] at h1
    rw [h1] at h2
    rw [abs_of_pos (sub_pos.2 ha.2), abs_of_pos (sub_pos.2 hlt), eq_sub_of_add_eq' h2]
    field_simp
    ring
  · rw [Set.uIoo_of_ge hbe] at ha
    have hlt : b < e := ha.1.trans ha.2
    have h1 := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hs hb he hlt (Set.Ioo_subset_Icc_self ha)
    simp only [id_eq] at h1
    rw [h1, abs_sub_comm b a, abs_sub_comm b e, abs_of_pos (sub_pos.2 ha.1), abs_of_pos (sub_pos.2 hlt)]

/-! ### One step of the descent -/

/-- The mean passage time from a reflecting end is finite. -/
private lemma passageMean_ne_top (hp : IsRegularDiffusion I P) (he : e ∈ closure I \ interior I) (hr : IsReflectingPoint P e) (hb : b ∈ interior I) :
    passageMean P b (e : EReal) ≠ ∞ := by
  obtain ⟨C, hC⟩ := ReflectPassage.mean hp he hr (interior_subset hb) fun h ↦ he.2 (h ▸ hb)
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC e Set.left_mem_uIcc)

/-- The passage from the end `e` to `b`, decomposed at a state `a` between them and then at the exit
from the segment. -/
private lemma passageMean_eq (hp : IsRegularDiffusion I P) (he : e ∈ closure I \ interior I) (heI : e ∈ I) (hr : IsReflectingPoint P e)
    (hb : b ∈ interior I) (ha : a ∈ Set.uIoo e b) (haI : a ∈ interior I) :
    passageMean P b (e : EReal) = passageMean P a (e : EReal) +
      ((∫⁻ w, timeToENNReal (firstHitTimePair (e : EReal) (b : EReal) w.1) ∂P (a : EReal)) +
        passageMean P b (e : EReal) * P (a : EReal) {w | firstHitTime (e : EReal) w.1 < firstHitTime (b : EReal) w.1}) := by
  have hbI := interior_subset hb
  have ha' := Set.uIoo_subset_uIcc_self ha
  have hfin := ReflectPassage.finite hp he hr (interior_subset haI) fun h ↦ he.2 (h ▸ haI)
  have h1 := passageMean_restart (b := b) hp.toIsDiffusion (e : EReal) (HitEvents.hit (a : EReal)) hfin (by
    filter_upwards [hp.ae_eval_zero (e : EReal)] with w hw
    refine HitEvents.cross w ?_
    rw [hw]
    exact coe_mem_uIcc ha')
  have h2 : ∫⁻ w, passageMean P b (w.1 ((firstHitTime (a : EReal) w.1).untopD 0)) ∂P (e : EReal) = passageMean P b (a : EReal) := by
    have := hp.isMarkovKernel
    have h3 : (fun w : ContinuousPath EReal ↦ passageMean P b (w.1 ((firstHitTime (a : EReal) w.1).untopD 0))) =ᵐ[P (e : EReal)]
        fun _ ↦ passageMean P b (a : EReal) := by
      filter_upwards [hfin] with w hw
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hw.ne
      rw [← hs, WithTop.untopD_coe, ((firstHitTime_eq_coe_iff w.2 _ s).1 hs.symm).1]
    rw [lintegral_congr_ae h3, lintegral_const, measure_univ, mul_one]
  have hfin' := CrossingLaw.ae_firstHitTimePair_lt_top hp heI hbI ha'
  have h4 := passageMean_restart (b := b) hp.toIsDiffusion (a : EReal) (HitEvents.hit_pair (e : EReal) (b : EReal)) hfin'
    (ae_of_all _ fun w ↦ min_le_right _ _)
  have h5 : ∫⁻ w, passageMean P b (w.1 ((firstHitTimePair (e : EReal) (b : EReal) w.1).untopD 0)) ∂P (a : EReal) =
      passageMean P b (e : EReal) * P (a : EReal) {w | firstHitTime (e : EReal) w.1 < firstHitTime (b : EReal) w.1} := by
    rw [← lintegral_indicator_const (CrossingLaw.measurableSet_firstHitTime_lt (b : EReal) (e : EReal))]
    refine lintegral_congr_ae ?_
    filter_upwards [hfin'] with w hw
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hw.ne
    rw [← hs, WithTop.untopD_coe]
    by_cases hE : firstHitTime (e : EReal) w.1 < firstHitTime (b : EReal) w.1
    · rw [firstHitTimePair, min_eq_left hE.le] at hs
      rw [((firstHitTime_eq_coe_iff w.2 _ s).1 hs.symm).1, Set.indicator_of_mem (by exact hE)]
    · rw [firstHitTimePair, min_eq_right (not_lt.1 hE)] at hs
      rw [((firstHitTime_eq_coe_iff w.2 _ s).1 hs.symm).1, Set.indicator_of_notMem (by exact hE), passageMean_self hp.toIsDiffusion]
  rw [h2, h4, h5] at h1
  exact h1

/-- One step of the descent: the mean passage time divided by the distance increases, from `a` to
`b`, by the integral of the weight. -/
private lemma quotient_eq (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hm : Interior I P m) (he : e ∈ closure I \ interior I)
    (heI : e ∈ I) (hr : IsReflectingPoint P e) (hb : b ∈ interior I) (ha : a ∈ Set.uIoo e b) (haI : a ∈ interior I) :
    passageMean P b (e : EReal) / ENNReal.ofReal |b - e| = passageMean P a (e : EReal) / ENNReal.ofReal |a - e| + ∫⁻ y, weight e b a y ∂m := by
  have := hp.isMarkovKernel
  obtain ⟨h1, h2, h3⟩ := abs_of_mem_uIoo ha
  have h4 := passageMean_eq hp he heI hr hb ha haI
  have h5 := measureReal_lt hp hs heI (interior_subset hb) ha
  rw [lintegral_firstHitTimePair hp hm heI (interior_subset hb) ha] at h4
  have hM := passageMean_ne_top hp he hr hb
  have hA := passageMean_ne_top hp he hr haI
  have hd : ENNReal.ofReal |a - e| ≠ 0 := (ENNReal.ofReal_pos.2 h1).ne'
  have hJ : ∫⁻ y, weight e b a y ∂m ≠ ∞ := by
    intro hJ
    rw [hJ, ENNReal.mul_top hd, top_add, add_top] at h4
    exact hM h4
  rw [Measure.real, h3] at h5
  have h6 := congrArg ENNReal.toReal h4
  rw [ENNReal.toReal_add hA (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ, ENNReal.mul_ne_top hM (measure_ne_top _ _)⟩),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ) (ENNReal.mul_ne_top hM (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, h5, ENNReal.toReal_ofReal h1.le] at h6
  have hb0 : 0 < |b - e| := h1.trans h2
  rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hJ, ← ENNReal.ofReal_div_of_pos hb0,
    ← ENNReal.ofReal_div_of_pos h1, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  congr 1
  field_simp at h6 ⊢
  linarith

/-! ### The limit at the end -/

/-- The integrals of the weights tend to the integral of the limiting weight, along the points
`e + (b - e) / (n + 2)`. -/
private lemma tendsto_lintegral_weight (hne : b ≠ e) :
    Tendsto (fun n : ℕ ↦ ∫⁻ y, weight e b (e + (b - e) / ((n : ℝ) + 2)) y ∂m) atTop
      (𝓝 (∫⁻ y in Set.uIoo e b, ENNReal.ofReal (2 * (1 - |y - e| / |b - e|)) ∂m)) := by
  have hb0 : 0 < |b - e| := abs_pos.2 (sub_ne_zero.2 hne)
  have hd (n : ℕ) : |e + (b - e) / ((n : ℝ) + 2) - e| = |b - e| / ((n : ℝ) + 2) := by
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hS : MeasurableSet (Set.uIoo e b) := measurableSet_Ioo
  rw [← lintegral_indicator hS]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (measurable_weight _ _ _).aemeasurable) (ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
  · intro n k hnk
    simp only [weight, hd]
    refine Set.indicator_le_indicator (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (n : ℝ) ≤ k := Nat.cast_le.2 hnk
    gcongr
  · by_cases hy : y ∈ Set.uIoo e b
    · refine tendsto_const_nhds.congr' ?_
      have hy0 := (abs_of_mem_uIoo hy).1
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (|b - e| / |y - e|)] with n hn
      simp only [weight, hd]
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, min_eq_left]
      rw [one_le_div (by positivity), div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hy0] at hn
      nlinarith
    · simp only [weight, Set.indicator_of_notMem hy]
      exact tendsto_const_nhds

/-- The formula for the mean passage time, with the infimum of the quotients by the distances. -/
private lemma passageMean_eq_iInf (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hm : Interior I P m) (he : e ∈ closure I \ interior I)
    (heI : e ∈ I) (hr : IsReflectingPoint P e) (hb : b ∈ interior I) :
    passageMean P b (e : EReal) / ENNReal.ofReal |b - e| = (⨅ a ∈ interior I, passageMean P a (e : EReal) / ENNReal.ofReal |a - e|) +
      ∫⁻ y in Set.uIoo e b, ENNReal.ofReal (2 * (1 - |y - e| / |b - e|)) ∂m := by
  have hne : b ≠ e := fun h ↦ he.2 (h ▸ hb)
  have hb0 : 0 < |b - e| := abs_pos.2 (sub_ne_zero.2 hne)
  let u : ℕ → ℝ := fun n ↦ e + (b - e) / ((n : ℝ) + 2)
  have hd (n : ℕ) : |u n - e| = |b - e| / ((n : ℝ) + 2) := by
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hmem (n : ℕ) : u n ∈ Set.uIoo e b := by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : u n = e + (b - e) * (1 / ((n : ℝ) + 2)) := by simp only [u]; ring
    rw [h3]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [Set.uIoo_of_ge hlt.le]
      constructor <;> nlinarith
    · rw [Set.uIoo_of_le hlt.le]
      constructor <;> nlinarith
  have hint (n : ℕ) : u n ∈ interior I :=
    interior_maximal (Set.uIoo_subset_uIcc_self.trans (hp.ordConnected.uIcc_subset heI (interior_subset hb))) isOpen_Ioo (hmem n)
  have hd0 : Tendsto (fun n ↦ |u n - e|) atTop (𝓝 0) := by
    simp only [hd]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop _
  have hlim : Tendsto (fun n ↦ passageMean P (u n) (e : EReal) / ENNReal.ofReal |u n - e|) atTop
      (𝓝 (⨅ a ∈ interior I, passageMean P a (e : EReal) / ENNReal.ofReal |a - e|)) := by
    refine tendsto_order.2 ⟨fun c hc ↦ Eventually.of_forall fun n ↦ hc.trans_le (iInf₂_le _ (hint n)), fun c hc ↦ ?_⟩
    simp only [iInf_lt_iff] at hc
    obtain ⟨a, ha, hac⟩ := hc
    have ha0 : 0 < |a - e| := abs_pos.2 (sub_ne_zero.2 fun h ↦ he.2 (h ▸ ha))
    filter_upwards [hd0.eventually_lt_const ha0] with n hn
    refine lt_of_le_of_lt ?_ hac
    rw [quotient_eq hp hs hm he heI hr ha (mem_uIoo_of_abs_lt hp ⟨heI, he.2⟩ (hint n) ha hn) (hint n)]
    exact le_self_add
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) (hlim.add (tendsto_lintegral_weight (m := m) hne))
  exact quotient_eq hp hs hm he heI hr hb (hmem n) (hint n)

/-- At a reflecting end `e` of a regular diffusion on a natural scale, with interior speed measure
`m`, there is a finite holding mass `k`: the measure `m` is finite near `e`, and the mean passage
time from `e` to an interior state `b` is the integral of `2 |b - y|` over the open segment between
`e` and `b`, plus the term `2 |b - e| k`. -/
theorem atom (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) (hm : Interior I P m) (he : e ∈ closure I \ interior I)
    (hr : IsReflectingPoint P e) :
    ∃ k : ℝ≥0, (∃ U ∈ 𝓝 e, m U < ∞) ∧ ∀ b ∈ interior I,
      (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (e : EReal)) =
        2 * ‖b - e‖ₑ * k + ∫⁻ y in Set.uIoo e b, 2 * ‖b - y‖ₑ ∂m := by
  have heI : e ∈ I := by
    obtain ⟨z, hz, hze⟩ := (isReflectingPoint_iff_not_isAbsorbingPoint hp (e : EReal)).2 hr
    rwa [EReal.coe_injective hze] at hz
  set L : ℝ≥0∞ := ⨅ a ∈ interior I, passageMean P a (e : EReal) / ENNReal.ofReal |a - e| with hL
  have hpos {b : ℝ} (hb : b ∈ interior I) : 0 < |b - e| := abs_pos.2 (sub_ne_zero.2 fun h ↦ he.2 (h ▸ hb))
  obtain ⟨b₀, hb₀⟩ := hp.nonempty_interior
  have hLtop : L ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.div_ne_top (passageMean_ne_top hp he hr hb₀) (ENNReal.ofReal_pos.2 (hpos hb₀)).ne') (iInf₂_le b₀ hb₀)
  have hk : 2 * ((L / 2).toNNReal : ℝ≥0∞) = L := by
    rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hLtop two_ne_zero), ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hform : ∀ b ∈ interior I, (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (e : EReal)) =
      2 * ‖b - e‖ₑ * (L / 2).toNNReal + ∫⁻ y in Set.uIoo e b, 2 * ‖b - y‖ₑ ∂m := by
    intro b hb
    have hb0 := hpos hb
    have h1 := passageMean_eq_iInf hp hs hm he heI hr hb
    have h2 : passageMean P b (e : EReal) = ENNReal.ofReal |b - e| * (passageMean P b (e : EReal) / ENNReal.ofReal |b - e|) :=
      (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 hb0).ne' ENNReal.ofReal_ne_top).symm
    change passageMean P b (e : EReal) = _
    rw [h2, h1, mul_add, ← hL, mul_right_comm, hk, Real.enorm_eq_ofReal_abs, mul_comm L]
    congr 1
    have hw : Measurable fun y : ℝ ↦ ENNReal.ofReal (2 * (1 - |y - e| / |b - e|)) := by fun_prop
    rw [← lintegral_const_mul _ hw]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
    rw [Real.enorm_eq_ofReal_abs, (abs_of_mem_uIoo hy).2.2, ← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    field_simp
  refine ⟨(L / 2).toNNReal, ?_, hform⟩
  -- the mass near the end is at most the integral of `2 |b₀ - y|` over the nearer half of the segment, up to a constant
  have hd := hpos hb₀
  refine ⟨Metric.ball e (|b₀ - e| / 2), Metric.ball_mem_nhds e (half_pos hd), ?_⟩
  have hfin : ∫⁻ y in Set.uIoo e b₀, 2 * ‖b₀ - y‖ₑ ∂m ≠ ∞ := by
    have h1 := passageMean_ne_top hp he hr hb₀
    rw [passageMean, hform b₀ hb₀] at h1
    exact (ENNReal.add_ne_top.1 h1).2
  have hsub : m (Metric.ball e (|b₀ - e| / 2)) ≤ m (Metric.ball e (|b₀ - e| / 2) ∩ Set.uIoo e b₀) := by
    have h1 : Metric.ball e (|b₀ - e| / 2) ⊆ (Metric.ball e (|b₀ - e| / 2) ∩ Set.uIoo e b₀) ∪ (interior I)ᶜ := by
      intro y hy
      by_cases hyI : y ∈ interior I
      · rw [Metric.mem_ball, Real.dist_eq] at hy
        exact Or.inl ⟨by rwa [Metric.mem_ball, Real.dist_eq], mem_uIoo_of_abs_lt hp ⟨heI, he.2⟩ hyI hb₀ (by linarith)⟩
      · exact Or.inr hyI
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [hm.2.1, add_zero]
  have hle : ENNReal.ofReal |b₀ - e| * m (Metric.ball e (|b₀ - e| / 2) ∩ Set.uIoo e b₀) ≤ ∫⁻ y in Set.uIoo e b₀, 2 * ‖b₀ - y‖ₑ ∂m := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono_ae' (Metric.isOpen_ball.measurableSet.inter measurableSet_Ioo) (ae_of_all _ fun y hy ↦ ?_)).trans
      (lintegral_mono_set Set.inter_subset_right)
    have h1 := hy.1
    rw [Metric.mem_ball, Real.dist_eq] at h1
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, (abs_of_mem_uIoo hy.2).2.2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hsub.trans_lt (lt_top_iff_ne_top.2 fun h ↦ hfin ?_)
  rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hd).ne'] at hle
  exact top_le_iff.1 hle

end ReflectingMass

end Internal.OneDimensionalDiffusions
end Kallenberg
