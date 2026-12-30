/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.Predictable
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ConditionalLawChecks
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.TerminalIntegralsCompensators
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.JumpDecomposition
public import Kallenberg.Compensator.RandomMeasures
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Mathlib.MeasureTheory.Constructions.Projective
public import Kallenberg.Internal.Compensator.NormInequality
public import Kallenberg.Internal.BrownianCalculus.Compensator

/-! # Pathwise exponentials and marked compensators

Pathwise exponential identities and predictability and integrability properties of marked
compensators. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.PointProcesses

/-! ### The pathwise identity -/

section Pathwise

/-- `expNegENN` is continuous on `[0, ∞]`. -/
theorem continuous_expNegENN : Continuous expNegENN := by
  have h : expNegENN = fun x ↦ ENNReal.ofReal (ENNReal.expNeg x) := funext expNegENN_eq_ofReal_expNeg
  rw [h]
  exact ENNReal.continuous_ofReal.comp continuous_expNeg

private lemma expNegENN_add_oneSubExpNeg (x : ℝ≥0∞) : expNegENN x + ENNReal.oneSubExpNeg x = 1 := by
  rw [oneSubExpNeg_eq_expNegENN]
  exact add_tsub_cancel_of_le (expNegENN_le_one x)

/-- The distribution function of a measure on `ℝ₊` without atoms is continuous. -/
lemma continuous_measure_Iic {β : Measure ℝ≥0} (hfin : ∀ r, β (Set.Iic r) < ∞) (h0 : ∀ r, β {r} = 0) :
    Continuous fun r ↦ β (Set.Iic r) := by
  refine continuous_iff_continuousAt.2 fun r₀ ↦ ?_
  have e (r : ℝ≥0) : β (Set.Iic r) = ∫⁻ x, (Set.Iic r).indicator 1 x ∂β := by
    rw [lintegral_indicator_one measurableSet_Iic]
  simp only [ContinuousAt, e]
  refine tendsto_lintegral_filter_of_dominated_convergence ((Set.Iic (r₀ + 1)).indicator 1)
    (.of_forall fun r ↦ measurable_one.indicator measurableSet_Iic) ?_ ?_ ?_
  · filter_upwards [Iic_mem_nhds (lt_add_one r₀)] with r hr
    refine .of_forall fun x ↦ ?_
    exact Set.indicator_le_indicator_of_subset (f := (1 : ℝ≥0 → ℝ≥0∞)) (Set.Iic_subset_Iic.2 hr) (fun _ ↦ zero_le) x
  · rw [lintegral_indicator_one measurableSet_Iic]
    exact (hfin _).ne
  · have h1 : ∀ᵐ x ∂β, x ≠ r₀ := by
      rw [ae_iff]
      simpa using h0 r₀
    filter_upwards [h1] with x hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [Ioi_mem_nhds h] with r hr
      rw [Set.indicator_of_mem (show x ∈ Set.Iic r₀ from h.le), Set.indicator_of_mem (show x ∈ Set.Iic r from le_of_lt hr)]
    · filter_upwards [Iio_mem_nhds h] with r hr
      rw [Set.indicator_of_notMem (show x ∉ Set.Iic r₀ from not_le.2 h),
        Set.indicator_of_notMem (show x ∉ Set.Iic r from not_le.2 hr)]

/-- For a measure `β` on `ℝ₊` without atoms, with distribution function `L`, `β {L ≤ y} = y ∧ β ℝ₊`.
-/
lemma measure_measure_Iic_le {β : Measure ℝ≥0} (hfin : ∀ r, β (Set.Iic r) < ∞) (h0 : ∀ r, β {r} = 0)
    (y : ℝ≥0∞) : β {r | β (Set.Iic r) ≤ y} = min y (β Set.univ) := by
  have hc := continuous_measure_Iic hfin h0
  have hm : Monotone fun r ↦ β (Set.Iic r) := fun _ _ h ↦ measure_mono (Set.Iic_subset_Iic.2 h)
  by_cases hA : ∀ r, β (Set.Iic r) ≤ y
  · have h1 : {r | β (Set.Iic r) ≤ y} = Set.univ := Set.eq_univ_of_forall hA
    rw [h1, min_eq_right]
    exact le_of_tendsto' (tendsto_measure_Iic_atTop β) hA
  · push Not at hA
    obtain ⟨t, ht⟩ := hA
    have hbdd : BddAbove {r | β (Set.Iic r) ≤ y} := ⟨t, fun r hr ↦ le_of_not_gt fun h ↦ (hm h.le |>.trans hr).not_gt ht⟩
    have hz : β (Set.Iic (0 : ℝ≥0)) ≤ y := by
      have : Set.Iic (0 : ℝ≥0) = {0} := by ext; simp
      rw [this, h0]; exact zero_le
    have hs : sSup {r | β (Set.Iic r) ≤ y} ∈ {r | β (Set.Iic r) ≤ y} :=
      (isClosed_le hc continuous_const).csSup_mem ⟨0, hz⟩ hbdd
    have heq : {r | β (Set.Iic r) ≤ y} = Set.Iic (sSup {r | β (Set.Iic r) ≤ y}) :=
      Set.Subset.antisymm (fun r hr ↦ le_csSup hbdd hr) fun r hr ↦ (hm hr).trans hs
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hc.continuousOn ⟨hz, ht.le⟩
    have h2 : β (Set.Iic (sSup {r | β (Set.Iic r) ≤ y})) = y :=
      le_antisymm hs (hr.symm.le.trans (hm (le_csSup hbdd (show β (Set.Iic r) ≤ y from hr.le))))
    rw [heq, h2, min_eq_left]
    exact ht.le.trans (measure_mono (Set.subset_univ _))

/-- The exponential `e^x` for `x` in `[0, ∞)`, used only for finite `x`. -/
noncomputable def expENN (x : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x.toReal)

/-- `expENN` is measurable. -/
theorem measurable_expENN : Measurable expENN :=
  (Real.measurable_exp.comp ENNReal.measurable_toReal).ennreal_ofReal

/-- `expENN` has finite values. -/
theorem expENN_ne_top (x : ℝ≥0∞) : expENN x ≠ ∞ := ENNReal.ofReal_ne_top

/-- `expENN` is monotone below a finite value. -/
theorem expENN_le {x y : ℝ≥0∞} (h : x ≤ y) (hy : y ≠ ∞) : expENN x ≤ expENN y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ENNReal.toReal_mono hy h))

/-- For finite `x`, `e^{-x} e^x = 1`. -/
theorem expNegENN_mul_expENN {x : ℝ≥0∞} (hx : x ≠ ∞) : expNegENN x * expENN x = 1 := by
  rw [expNegENN_eq_ofReal_exp_of_ne_top hx, expENN, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  simp

/-- For a finite measure `β` on `ℝ₊` without atoms, with distribution function `L`,
`e^{L_∞} = 1 + ∫ e^L dL`. -/
private lemma expENN_eq_one_add_lintegral {β : Measure ℝ≥0} [IsFiniteMeasure β] (h0 : ∀ r, β {r} = 0) :
    expENN (β Set.univ) = 1 + ∫⁻ r, expENN (β (Set.Iic r)) ∂β := by
  have hfin (r : ℝ≥0) : β (Set.Iic r) < ∞ := measure_lt_top _ _
  have hc := continuous_measure_Iic hfin h0
  have hφ : Measurable fun r ↦ (β (Set.Iic r)).toReal := ENNReal.measurable_toReal.comp hc.measurable
  have hΛ : 0 ≤ (β Set.univ).toReal := ENNReal.toReal_nonneg
  have hmap : β.map (fun r ↦ (β (Set.Iic r)).toReal) = volume.restrict (Set.Ioc 0 (β Set.univ).toReal) := by
    refine Measure.ext_of_Iic _ _ fun y ↦ ?_
    rw [Measure.map_apply hφ measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    have e1 : Set.Iic y ∩ Set.Ioc 0 (β Set.univ).toReal = Set.Ioc 0 (min y (β Set.univ).toReal) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, le_min_iff]; tauto
    rw [e1, Real.volume_Ioc, sub_zero]
    rcases lt_or_ge y 0 with hy | hy
    · have e2 : (fun r ↦ (β (Set.Iic r)).toReal) ⁻¹' Set.Iic y = ∅ := by
        ext r
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact hy.trans_le ENNReal.toReal_nonneg
      rw [e2, measure_empty, ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans hy.le)]
    · have e2 : (fun r ↦ (β (Set.Iic r)).toReal) ⁻¹' Set.Iic y = {r | β (Set.Iic r) ≤ ENNReal.ofReal y} := by
        ext r
        exact (ENNReal.le_ofReal_iff_toReal_le (hfin r).ne hy).symm
      rw [e2, measure_measure_Iic_le hfin h0, ENNReal.ofReal_min, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h1 : ∫⁻ r, expENN (β (Set.Iic r)) ∂β = ∫⁻ y in Set.Ioc 0 (β Set.univ).toReal, ENNReal.ofReal (Real.exp y) := by
    rw [← hmap, lintegral_map (by fun_prop) hφ]
    rfl
  have h2 : ∫⁻ y in Set.Ioc 0 (β Set.univ).toReal, ENNReal.ofReal (Real.exp y) =
      ENNReal.ofReal (Real.exp (β Set.univ).toReal - 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((Real.continuous_exp.intervalIntegrable _ _).1) (.of_forall fun y ↦ (Real.exp_pos y).le),
      ← intervalIntegral.integral_of_le hΛ, integral_exp, Real.exp_zero]
  rw [h1, h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 (Real.one_le_exp hΛ)), expENN]
  congr 1
  ring

/-- The previous identity up to the time `s`. -/
private lemma expENN_Iic_eq {β : Measure ℝ≥0} [IsFiniteMeasure β] (h0 : ∀ r, β {r} = 0) (s : ℝ≥0) :
    expENN (β (Set.Iic s)) = 1 + ∫⁻ r in Set.Iic s, expENN (β (Set.Iic r)) ∂β := by
  have h := expENN_eq_one_add_lintegral (β := β.restrict (Set.Iic s))
    fun r ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans (h0 r).le) zero_le
  rw [Measure.restrict_apply_univ] at h
  rw [h]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Iic fun r hr ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Iic, min_eq_left (show r ≤ s from hr)]

/-- The jump identity for finitely many jumps at distinct times. -/
private lemma jump_identity_finset {ι : Type*} {s : ι → ℝ≥0} (hs : Function.Injective s) (f : ι → ℝ≥0∞) (r : ℝ≥0)
    (I : Finset ι) :
    expNegENN (∑ i ∈ I, f i) + ∑ i ∈ I, (if r ≤ s i then
      expNegENN (∑ j ∈ I, if s j < s i then f j else 0) * ENNReal.oneSubExpNeg (f i) else 0) =
        expNegENN (∑ j ∈ I, if s j < r then f j else 0) := by
  classical
  induction I using Finset.induction_on_max_value s with
  | empty => simp
  | insert a I ha hmax ih =>
    have hlt : ∀ j ∈ I, s j < s a := fun j hj ↦
      lt_of_le_of_ne (hmax j hj) fun h ↦ ha (hs h ▸ hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have e1 : ∑ j ∈ I, (if s j < s a then f j else 0) = ∑ j ∈ I, f j :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left (hlt j hj)
    have e2 : ∑ i ∈ I, (if r ≤ s i then expNegENN (∑ j ∈ insert a I, if s j < s i then f j else 0) *
        ENNReal.oneSubExpNeg (f i) else 0) =
        ∑ i ∈ I, (if r ≤ s i then expNegENN (∑ j ∈ I, if s j < s i then f j else 0) *
        ENNReal.oneSubExpNeg (f i) else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_insert ha, ite_eq_right (not_lt.2 (hmax i hi)), zero_add]
    rw [e2, e1, ite_eq_right (lt_irrefl _), zero_add]
    by_cases hr : r ≤ s a
    · rw [ite_eq_left hr, ite_eq_right (not_lt.2 hr), zero_add, ← ih, ← add_assoc]
      congr 1
      rw [expNegENN_add, mul_comm (expNegENN (f a)), ← mul_add, expNegENN_add_oneSubExpNeg, mul_one]
    · rw [ite_eq_right hr, zero_add, ite_eq_left (not_le.1 hr)]
      have e3 : ∑ i ∈ I, (if r ≤ s i then expNegENN (∑ j ∈ I, if s j < s i then f j else 0) *
          ENNReal.oneSubExpNeg (f i) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le.2 ((hlt i hi).trans (not_le.1 hr)))
      have e4 : ∑ j ∈ I, (if s j < r then f j else 0) = ∑ j ∈ I, f j :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_left ((hlt j hj).trans (not_le.1 hr))
      rw [e3, e4, add_zero]

/-- The jump identity for countably many jumps at distinct times. -/
private lemma jump_identity_tsum {ι : Type*} [Countable ι] {s : ι → ℝ≥0} (hs : Function.Injective s) (f : ι → ℝ≥0∞)
    (hf : ∑' i, ENNReal.oneSubExpNeg (f i) ≠ ∞) (r : ℝ≥0) :
    expNegENN (∑' i, f i) + ∑' i, (if r ≤ s i then
      expNegENN (∑' j, if s j < s i then f j else 0) * ENNReal.oneSubExpNeg (f i) else 0) =
        expNegENN (∑' j, if s j < r then f j else 0) := by
  classical
  have hE (g : ι → ℝ≥0∞) : Tendsto (fun I : Finset ι ↦ expNegENN (∑ i ∈ I, g i)) atTop (𝓝 (expNegENN (∑' i, g i))) :=
    (continuous_expNegENN.tendsto _).comp ENNReal.summable.hasSum
  let mι : MeasurableSpace ι := ⊤
  have hsum : Tendsto (fun I : Finset ι ↦ ∑ i ∈ I, (if r ≤ s i then
      expNegENN (∑ j ∈ I, if s j < s i then f j else 0) * ENNReal.oneSubExpNeg (f i) else 0)) atTop
      (𝓝 (∑' i, (if r ≤ s i then
        expNegENN (∑' j, if s j < s i then f j else 0) * ENNReal.oneSubExpNeg (f i) else 0))) := by
    have e1 (I : Finset ι) : ∑ i ∈ I, (if r ≤ s i then
        expNegENN (∑ j ∈ I, if s j < s i then f j else 0) * ENNReal.oneSubExpNeg (f i) else 0) =
        ∫⁻ i, (if i ∈ I then (if r ≤ s i then
        expNegENN (∑ j ∈ I, if s j < s i then f j else 0) * ENNReal.oneSubExpNeg (f i) else 0) else 0) ∂Measure.count := by
      rw [lintegral_count, tsum_eq_sum (s := I) fun i hi ↦ ite_eq_right hi]
      exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi).symm
    simp only [e1]
    rw [← lintegral_count]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun i ↦ ENNReal.oneSubExpNeg (f i))
      (.of_forall fun I ↦ measurable_from_top) (.of_forall fun I ↦ .of_forall fun i ↦ ?_)
      (by rwa [lintegral_count]) (.of_forall fun i ↦ ?_)
    · split_ifs
      · exact mul_le_of_le_one_left zero_le (expNegENN_le_one _)
      · exact zero_le
      · exact zero_le
    · by_cases hr : r ≤ s i
      · simp only [ite_eq_left hr]
        have h1 := ENNReal.Tendsto.mul_const (b := ENNReal.oneSubExpNeg (f i))
          (hE fun j ↦ if s j < s i then f j else 0)
          (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (oneSubExpNeg_le_one _)))
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop {i}] with I hI
        rw [ite_eq_left (hI (Finset.mem_singleton_self i))]
      · simp only [ite_eq_right hr, ite_self]
        exact tendsto_const_nhds
  have h1 := (hE f).add hsum
  simp only [jump_identity_finset hs f r] at h1
  exact tendsto_nhds_unique h1 (hE fun j ↦ if s j < r then f j else 0)

variable {K : Type*} [MeasurableSpace K]

/-- The jump identity for a sum of unit masses at distinct times. -/
private lemma jump_identity {ι : Type*} [Countable ι] {z : ι → ℝ≥0 × K} (hz : Function.Injective fun i ↦ (z i).1)
    {F : ℝ≥0 × K → ℝ≥0∞} (hF : Measurable F) {ξ : Measure (ℝ≥0 × K)} (hξ : ξ = Measure.sum fun i ↦ Measure.dirac (z i))
    (hfin : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ξ ≠ ∞) (r : ℝ≥0) :
    expNegENN (∫⁻ p, F p ∂ξ) + ∫⁻ p in {p | r ≤ p.1}, expNegENN (∫⁻ q in {q | q.1 < p.1}, F q ∂ξ) *
      ENNReal.oneSubExpNeg (F p) ∂ξ = expNegENN (∫⁻ q in {q | q.1 < r}, F q ∂ξ) := by
  have hlt (t : ℝ≥0) : MeasurableSet {q : ℝ≥0 × K | q.1 < t} := measurable_fst measurableSet_Iio
  have hle (t : ℝ≥0) : MeasurableSet {q : ℝ≥0 × K | t ≤ q.1} := measurable_fst measurableSet_Ici
  have hsum {g : ℝ≥0 × K → ℝ≥0∞} (hg : Measurable g) : ∫⁻ p, g p ∂ξ = ∑' i, g (z i) := by
    rw [hξ, lintegral_sum_measure]
    exact tsum_congr fun i ↦ lintegral_dirac' _ hg
  have hN (t : ℝ≥0) : ∫⁻ q in {q | q.1 < t}, F q ∂ξ = ∑' j, if (z j).1 < t then F (z j) else 0 := by
    rw [← lintegral_indicator (hlt t), hsum (hF.indicator (hlt t))]
    exact tsum_congr fun j ↦ by simp [Set.indicator_apply]
  have hGm : Measurable fun p : ℝ≥0 × K ↦ ENNReal.oneSubExpNeg (F p) := measurable_oneSubExpNeg.comp hF
  have hum : Measurable fun t : ℝ≥0 ↦ expNegENN (∫⁻ q in {q : ℝ≥0 × K | q.1 < t}, F q ∂ξ) :=
    Antitone.measurable fun s t hst ↦ expNegENN_antitone
      (lintegral_mono_set fun q (hq : q.1 < s) ↦ lt_of_lt_of_le hq hst)
  have hWm : Measurable fun p : ℝ≥0 × K ↦
      expNegENN (∫⁻ q in {q : ℝ≥0 × K | q.1 < p.1}, F q ∂ξ) * ENNReal.oneSubExpNeg (F p) :=
    (hum.comp measurable_fst).mul hGm
  rw [← lintegral_indicator (hle r), hsum (hWm.indicator (hle r)), hsum hF, hN]
  rw [hsum hGm] at hfin
  rw [← jump_identity_tsum hz (fun i ↦ F (z i)) hfin r]
  congr 1
  refine tsum_congr fun i ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hN]

/-- The pathwise identity: `ξ` is a sum of unit masses at distinct times, `ν` has no mass at fixed
times, `F ≥ 0` and `G = 1 - e^{-F}`. With `N_t = ∫_{[0, t]} F dξ` and `L_t = ∫_{[0, t]} G dν`,
`e^{-N_∞} e^{L_∞} + ∫ e^{-N_{t-}} e^{L_t} G dξ = 1 + ∫ e^{-N_{t-}} e^{L_t} G dν`. -/
theorem expNegENN_lintegral_mul_expENN_add_lintegral_eq {ι : Type*} [Countable ι] {z : ι → ℝ≥0 × K} (hz : Function.Injective fun i ↦ (z i).1)
    {F : ℝ≥0 × K → ℝ≥0∞} (hF : Measurable F) {ξ ν : Measure (ℝ≥0 × K)}
    (hξ : ξ = Measure.sum fun i ↦ Measure.dirac (z i)) (hfin : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ξ ≠ ∞)
    (hν : ∀ t, ν ({t} ×ˢ Set.univ) = 0) (hνfin : ∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ν ≠ ∞) :
    expNegENN (∫⁻ p, F p ∂ξ) * expENN (∫⁻ p, ENNReal.oneSubExpNeg (F p) ∂ν) +
      ∫⁻ p, expNegENN (∫⁻ q in {q | q.1 < p.1}, F q ∂ξ) *
        expENN (∫⁻ q in {q | q.1 ≤ p.1}, ENNReal.oneSubExpNeg (F q) ∂ν) * ENNReal.oneSubExpNeg (F p) ∂ξ =
      1 + ∫⁻ p, expNegENN (∫⁻ q in {q | q.1 < p.1}, F q ∂ξ) *
        expENN (∫⁻ q in {q | q.1 ≤ p.1}, ENNReal.oneSubExpNeg (F q) ∂ν) * ENNReal.oneSubExpNeg (F p) ∂ν := by
  set G : ℝ≥0 × K → ℝ≥0∞ := fun p ↦ ENNReal.oneSubExpNeg (F p) with hG
  have hGm : Measurable G := measurable_oneSubExpNeg.comp hF
  set u : ℝ≥0 → ℝ≥0∞ := fun t ↦ expNegENN (∫⁻ q in {q : ℝ≥0 × K | q.1 < t}, F q ∂ξ) with hu
  have hum : Measurable u := Antitone.measurable fun s t hst ↦ expNegENN_antitone
    (lintegral_mono_set fun q (hq : q.1 < s) ↦ lt_of_lt_of_le hq hst)
  let a : Measure ℝ≥0 := (ξ.withDensity G).map Prod.fst
  let b : Measure ℝ≥0 := (ν.withDensity G).map Prod.fst
  have hab {ζ : Measure (ℝ≥0 × K)} {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ t, g t ∂(ζ.withDensity G).map Prod.fst = ∫⁻ p, g p.1 * G p ∂ζ := by
    rw [lintegral_map hg measurable_fst, lintegral_withDensity_eq_lintegral_mul _ hGm
      (show Measurable fun p : ℝ≥0 × K ↦ g p.1 from hg.comp measurable_fst)]
    exact lintegral_congr fun p ↦ mul_comm _ _
  have hab' {ζ : Measure (ℝ≥0 × K)} {B : Set ℝ≥0} (hB : MeasurableSet B) :
      (ζ.withDensity G).map Prod.fst B = ∫⁻ p in {p | p.1 ∈ B}, G p ∂ζ := by
    rw [Measure.map_apply measurable_fst hB, withDensity_apply _ (measurable_fst hB)]
    rfl
  have ha : IsFiniteMeasure a := ⟨by
    rw [hab' MeasurableSet.univ]; simpa [hG] using hfin.lt_top⟩
  have hbu : b Set.univ = ∫⁻ p, G p ∂ν := by rw [hab' MeasurableSet.univ]; simp
  have hb : IsFiniteMeasure b := ⟨by rw [hbu]; exact hνfin.lt_top⟩
  have hb0 (t : ℝ≥0) : b {t} = 0 := by
    rw [hab' (measurableSet_singleton t)]
    refine setLIntegral_measure_zero _ _ ?_
    have : {p : ℝ≥0 × K | p.1 ∈ ({t} : Set ℝ≥0)} = {t} ×ˢ Set.univ := by ext p; simp
    rw [this, hν]
  have hbI (t : ℝ≥0) : ∫⁻ q in {q | q.1 ≤ t}, G q ∂ν = b (Set.Iic t) := (hab' measurableSet_Iic).symm
  set c : ℝ≥0 → ℝ≥0∞ := fun t ↦ expENN (b (Set.Iic t)) with hc
  have hcm : Measurable c := measurable_expENN.comp
    (Monotone.measurable fun s t hst ↦ measure_mono (Set.Iic_subset_Iic.2 hst))
  have hJ (r : ℝ≥0) : expNegENN (∫⁻ p, F p ∂ξ) + ∫⁻ t in Set.Ici r, u t ∂a = u r := by
    refine Eq.trans ?_ (jump_identity hz hF hξ hfin r)
    congr 1
    rw [← lintegral_indicator measurableSet_Ici, hab (hum.indicator measurableSet_Ici),
      ← lintegral_indicator (show MeasurableSet {p : ℝ≥0 × K | r ≤ p.1} from measurable_fst measurableSet_Ici)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : r ≤ p.1
    · rw [Set.indicator_of_mem (show p.1 ∈ Set.Ici r from hp), Set.indicator_of_mem (show p ∈ {p : ℝ≥0 × K | r ≤ p.1} from hp)]
    · rw [Set.indicator_of_notMem (show p.1 ∉ Set.Ici r from hp),
        Set.indicator_of_notMem (show p ∉ {p : ℝ≥0 × K | r ≤ p.1} from hp), zero_mul]
  have hu0 : u 0 = 1 := by
    simp [hu, expNegENN_zero]
  have hJ0 : expNegENN (∫⁻ p, F p ∂ξ) + ∫⁻ t, u t ∂a = 1 := by
    have h := hJ 0
    have e : Set.Ici (0 : ℝ≥0) = Set.univ := by ext; simp
    rwa [hu0, e, setLIntegral_univ] at h
  have hξI : ∫⁻ p, u p.1 * expENN (∫⁻ q in {q | q.1 ≤ p.1}, G q ∂ν) * G p ∂ξ = ∫⁻ t, u t * c t ∂a := by
    rw [hab (show Measurable fun t ↦ u t * c t from hum.mul hcm)]
    simp only [hbI, hc]
  have hνI : ∫⁻ p, u p.1 * expENN (∫⁻ q in {q | q.1 ≤ p.1}, G q ∂ν) * G p ∂ν = ∫⁻ t, c t * u t ∂b := by
    rw [hab (show Measurable fun t ↦ c t * u t from hcm.mul hum)]
    refine lintegral_congr fun p ↦ ?_
    simp only [hbI, hc]
    rw [mul_comm (u p.1)]
  have hswap : ∫⁻ t, u t * ∫⁻ r in Set.Iic t, c r ∂b ∂a = ∫⁻ r, c r * ∫⁻ t in Set.Ici r, u t ∂a ∂b := by
    have hm : Measurable (Function.uncurry fun (t r : ℝ≥0) ↦ (Set.Iic t).indicator (fun r ↦ u t * c r) r) := by
      have : (Function.uncurry fun (t r : ℝ≥0) ↦ (Set.Iic t).indicator (fun r ↦ u t * c r) r) =
          {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator fun p ↦ u p.1 * c p.2 := by
        ext ⟨t, r⟩; simp [Set.indicator_apply, Function.uncurry]
      rw [this]
      exact ((hum.comp measurable_fst).mul (hcm.comp measurable_snd)).indicator (measurableSet_le measurable_snd measurable_fst)
    calc ∫⁻ t, u t * ∫⁻ r in Set.Iic t, c r ∂b ∂a
        = ∫⁻ t, ∫⁻ r, (Set.Iic t).indicator (fun r ↦ u t * c r) r ∂b ∂a := by
          refine lintegral_congr fun t ↦ ?_
          rw [lintegral_indicator measurableSet_Iic, lintegral_const_mul _ hcm]
      _ = ∫⁻ r, ∫⁻ t, (Set.Iic t).indicator (fun r ↦ u t * c r) r ∂a ∂b := lintegral_lintegral_swap hm.aemeasurable
      _ = ∫⁻ r, c r * ∫⁻ t in Set.Ici r, u t ∂a ∂b := by
          refine lintegral_congr fun r ↦ ?_
          rw [← lintegral_const_mul _ hum, ← lintegral_indicator measurableSet_Ici]
          refine lintegral_congr fun t ↦ ?_
          simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, mul_comm]
  have hmain : expNegENN (∫⁻ p, F p ∂ξ) * expENN (b Set.univ) + ∫⁻ t, u t * c t ∂a = 1 + ∫⁻ t, c t * u t ∂b := by
    have e1 : ∫⁻ t, u t * c t ∂a = ∫⁻ t, u t ∂a + ∫⁻ r, c r * ∫⁻ t in Set.Ici r, u t ∂a ∂b := by
      rw [← hswap, ← lintegral_add_left hum]
      refine lintegral_congr fun t ↦ ?_
      simp only [hc]
      rw [expENN_Iic_eq hb0 t, mul_add, mul_one]
    have e2 : ∫⁻ t, c t * u t ∂b = expNegENN (∫⁻ p, F p ∂ξ) * ∫⁻ t, c t ∂b + ∫⁻ r, c r * ∫⁻ t in Set.Ici r, u t ∂a ∂b := by
      rw [← lintegral_const_mul _ hcm, ← lintegral_add_left (hcm.const_mul _)]
      refine lintegral_congr fun r ↦ ?_
      rw [← hJ r, mul_add, mul_comm (c r)]
    rw [e1, e2, expENN_eq_one_add_lintegral hb0, mul_add, mul_one, ← hJ0]
    simp only [hc]
    ring
  rw [hξI, hνI, ← hbu]
  exact hmain

end Pathwise

/-! ### Predictability of the integrals up to a time -/

section Predictability

variable {Ω K : Type*} [MeasurableSpace K] [Bornology K] [LocalizedSpace K]
/-- Under the stated hypotheses, proves
`Bornology.IsBounded (Set.Iic t ×ˢ LocalizedSpace.seq K n : Set (ℝ≥0 × K))`. -/
lemma isBounded_Iic_prod_seq (t : ℝ≥0) (n : ℕ) :
    Bornology.IsBounded (Set.Iic t ×ˢ LocalizedSpace.seq K n : Set (ℝ≥0 × K)) :=
  ((Metric.isBounded_Icc (0 : ℝ≥0) t).subset fun _ hx ↦ ⟨zero_le, hx⟩).prod (LocalizedSpace.isBounded_seq n)

omit [Bornology K] [LocalizedSpace K] in
/-- Time `0` is not seen by a measure without mass there. -/
private lemma measure_Iic_prod_eq {ν : Measure (ℝ≥0 × K)} (h0 : ν ({0} ×ˢ Set.univ) = 0) (t : ℝ≥0) (B : Set K) :
    ν (Set.Iic t ×ˢ B) = ν (Set.Ioc 0 t ×ˢ B) := by
  refine le_antisymm ?_ (measure_mono (Set.prod_mono Set.Ioc_subset_Iic_self subset_rfl))
  calc ν (Set.Iic t ×ˢ B) ≤ ν ({0} ×ˢ Set.univ ∪ Set.Ioc 0 t ×ˢ B) := by
        refine measure_mono fun p hp ↦ ?_
        rcases eq_or_ne p.1 0 with h | h
        · exact Or.inl ⟨h, trivial⟩
        · exact Or.inr ⟨⟨pos_iff_ne_zero.2 h, hp.1⟩, hp.2⟩
    _ ≤ 0 + ν (Set.Ioc 0 t ×ˢ B) := (measure_union_le _ _).trans (by rw [h0])
    _ = _ := zero_add _

/-- Measurability of the integrals up to a fixed time, for a general σ-field on `Ω`. -/
private lemma measurable_setLIntegral_le [MeasurableSpace Ω] {ξ : Ω → Measure (ℝ≥0 × K)}
    (h0 : ∀ ω, ξ ω ({0} ×ˢ Set.univ) = 0) (hfin : ∀ ω, (ξ ω).IsBoundedlyFinite) (t : ℝ≥0)
    (hm : ∀ r ≤ t, ∀ B : Set K, MeasurableSet B → Bornology.IsBounded B → Measurable fun ω ↦ ξ ω (Set.Ioc 0 r ×ˢ B))
    {g : Ω × (ℝ≥0 × K) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω ↦ ∫⁻ p in {p : ℝ≥0 × K | p.1 ≤ t}, g (ω, p) ∂ξ ω := by
  have hAm (n : ℕ) : MeasurableSet (Set.Iic t ×ˢ LocalizedSpace.seq K n : Set (ℝ≥0 × K)) :=
    measurableSet_Iic.prod (LocalizedSpace.measurableSet_seq n)
  have hf (n : ℕ) (ω : Ω) : IsFiniteMeasure ((ξ ω).restrict (Set.Iic t ×ˢ LocalizedSpace.seq K n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hfin ω).measure_lt_top_of_isBounded (isBounded_Iic_prod_seq t n)⟩
  have hκ (n : ℕ) : Measurable fun ω ↦ (ξ ω).restrict (Set.Iic t ×ˢ LocalizedSpace.seq K n) := by
    have hgen : (inferInstance : MeasurableSpace (ℝ≥0 × K)) = MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) (Set.range Set.Iic) {B : Set K | MeasurableSet B}) := by
      refine (generateFrom_eq_prod ?_ MeasurableSpace.generateFrom_measurableSet ?_ isCountablySpanning_measurableSet).symm
      · rw [← borel_eq_generateFrom_Iic]
        exact (BorelSpace.measurable_eq).symm
      · refine ⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun n ↦ ⟨n, rfl⟩, Set.eq_univ_of_forall fun x ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_ge x
        exact Set.mem_iUnion.2 ⟨n, hn⟩
    refine Measurable.measure_of_isPiSystem hgen (isPiSystem_Iic.prod MeasurableSpace.isPiSystem_measurableSet) ?_ ?_
    · rintro _ ⟨_, ⟨r, rfl⟩, B, hB, rfl⟩
      have e (ω : Ω) : (ξ ω).restrict (Set.Iic t ×ˢ LocalizedSpace.seq K n) (Set.Iic r ×ˢ B) =
          ξ ω (Set.Ioc 0 (min r t) ×ˢ (B ∩ LocalizedSpace.seq K n)) := by
        rw [Measure.restrict_apply (measurableSet_Iic.prod hB), Set.prod_inter_prod, Set.Iic_inter_Iic, measure_Iic_prod_eq (h0 ω)]
      simp only [e]
      exact hm _ (min_le_right _ _) _ (hB.inter (LocalizedSpace.measurableSet_seq n))
        ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right)
    · have e (ω : Ω) : (ξ ω).restrict (Set.Iic t ×ˢ LocalizedSpace.seq K n) Set.univ =
          ξ ω (Set.Ioc 0 t ×ˢ LocalizedSpace.seq K n) := by
        rw [Measure.restrict_apply_univ, measure_Iic_prod_eq (h0 ω)]
      simp only [e]
      exact hm _ le_rfl _ (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)
  have hU : {p : ℝ≥0 × K | p.1 ≤ t} = ⋃ n, Set.Iic t ×ˢ LocalizedSpace.seq K n := by
    rw [← Set.prod_iUnion, LocalizedSpace.iUnion_seq]
    ext p
    simp
  have hd : Directed (· ⊆ ·) fun n ↦ (Set.Iic t ×ˢ LocalizedSpace.seq K n : Set (ℝ≥0 × K)) :=
    Monotone.directed_le fun _ _ h ↦ Set.prod_mono subset_rfl (LocalizedSpace.monotone_seq h)
  have e (ω : Ω) : ∫⁻ p in {p : ℝ≥0 × K | p.1 ≤ t}, g (ω, p) ∂ξ ω =
      ⨆ n, ∫⁻ p, g (ω, p) ∂(ξ ω).restrict (Set.Iic t ×ˢ LocalizedSpace.seq K n) := by
    rw [hU, setLIntegral_iUnion_of_directed _ hd]
  simp only [e]
  refine Measurable.iSup fun n ↦ ?_
  let κ : Kernel Ω (ℝ≥0 × K) := ⟨_, hκ n⟩
  have hκf : IsSFiniteKernel κ := Kernel.isSFiniteKernel_of_isBoundedlyFinite κ fun ω ↦ by
    have := hf n ω
    exact inferInstanceAs (((ξ ω).restrict (Set.Iic t ×ˢ LocalizedSpace.seq K n)).IsBoundedlyFinite)
  exact Measurable.lintegral_kernel_prod_right' (κ := κ) hg

variable {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

omit [Bornology K] [LocalizedSpace K] in
/-- Up to the time `t`, a predictable set is measurable for `𝓕 t`. -/
private lemma measurable_min_predictable (t : ℝ≥0) :
    Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace (ℝ≥0 × K)), 𝓕.predictable.prod (inferInstance : MeasurableSpace K)]
      fun q : Ω × (ℝ≥0 × K) ↦ ((min q.2.1 t, q.1), q.2.2) := by
  have h1 : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace (ℝ≥0 × K)), 𝓕.predictable]
      fun q : Ω × (ℝ≥0 × K) ↦ (min q.2.1 t, q.1) := by
    have hfst : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace (ℝ≥0 × K)), 𝓕 t]
        fun q : Ω × (ℝ≥0 × K) ↦ q.1 := @measurable_fst _ _ (𝓕 t) _
    have hsnd : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace (ℝ≥0 × K))]
        fun q : Ω × (ℝ≥0 × K) ↦ min q.2.1 t :=
      (measurable_fst.comp (@measurable_snd _ _ (𝓕 t) _)).min measurable_const
    refine @measurable_generateFrom _ _ ((𝓕 t).prod (inferInstance : MeasurableSpace (ℝ≥0 × K))) _ _ ?_
    rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · exact (hsnd (measurableSet_singleton _)).inter (hfst (𝓕.mono bot_le A hA))
    · rcases lt_or_ge i t with h | h
      · exact (hsnd measurableSet_Ioi).inter (hfst (𝓕.mono h.le A hA))
      · have e : (fun q : Ω × (ℝ≥0 × K) ↦ (min q.2.1 t, q.1)) ⁻¹' (Set.Ioi i ×ˢ A) = ∅ := by
          ext q
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h' ↦ absurd (h'.trans_le (min_le_right _ _)) (not_lt.2 h)
        rw [e]
        exact @MeasurableSet.empty _ ((𝓕 t).prod (inferInstance : MeasurableSpace (ℝ≥0 × K)))
  exact h1.prodMk (measurable_snd.comp (@measurable_snd _ _ (𝓕 t) _))

/-- For an adapted `ξ` and a predictable `F ≥ 0`, the integral of `F` up to the time `t` is
measurable for `𝓕 t`. -/
private lemma measurable_setLIntegral_le_of_isAdaptedMeasure {ξ : Ω → Measure (ℝ≥0 × K)} (hξ : IsMarkedRandomMeasure ξ)
    (had : IsAdaptedMeasure 𝓕 ξ) {F : ℝ≥0 → Ω → K → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ ∫⁻ p in {p : ℝ≥0 × K | p.1 ≤ t}, F p.1 ω p.2 ∂ξ ω := by
  have h := @measurable_setLIntegral_le Ω K _ _ _ (𝓕 t) ξ hξ.measure_zero hξ.isBoundedlyFinite t (fun r hr B hB hb ↦ ?_)
    (fun q ↦ F (min q.2.1 t) q.1 q.2.2) (hF.comp (measurable_min_predictable t))
  · refine (congrArg (@Measurable Ω ℝ≥0∞ (𝓕 t) _) (funext fun ω ↦ ?_)).mp h
    refine setLIntegral_congr_fun (measurable_fst measurableSet_Iic) fun p hp ↦ ?_
    simp only [min_eq_left (show p.1 ≤ t from hp)]
  · have e (ω : Ω) : ξ ω (Set.Ioc 0 r ×ˢ B) = ENNReal.ofReal (markProcess ξ B r ω) := by
      rw [markProcess, ENNReal.ofReal_toReal]
      exact ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 r).prod hb)).ne
    simp only [e]
    exact ENNReal.measurable_ofReal.comp ((had B hB hb r).mono (𝓕.mono hr) le_rfl)

/-- For an adapted `ξ` and a predictable `F ≥ 0`, the integral of `F` over the times before `t` is
predictable. -/
theorem measurable_predictable_setLIntegral_lt {ξ : Ω → Measure (ℝ≥0 × K)} (hξ : IsMarkedRandomMeasure ξ)
    (had : IsAdaptedMeasure 𝓕 ξ) {F : ℝ≥0 → Ω → K → ℝ≥0∞} (hF : IsPredictableOnMarks 𝓕 F) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ ∫⁻ q in {q : ℝ≥0 × K | q.1 < p.1}, F q.1 p.2 q.2 ∂ξ p.2 := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  have hU (t : ℝ≥0) : {q : ℝ≥0 × K | q.1 < t} = ⋃ n, {q : ℝ≥0 × K | q.1 ≤ d n ∧ d n < t} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨n, h1, h2⟩ ↦ h1.trans_lt h2⟩
    obtain ⟨y, ⟨n, rfl⟩, h1, h2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h
    exact ⟨n, h1.le, h2⟩
  have hd (t : ℝ≥0) : Directed (· ⊆ ·) fun n ↦ {q : ℝ≥0 × K | q.1 ≤ d n ∧ d n < t} := by
    intro n k
    by_cases hn : d n < t
    · by_cases hk : d k < t
      · rcases le_total (d n) (d k) with h | h
        · exact ⟨k, fun q hq ↦ ⟨hq.1.trans h, hk⟩, subset_rfl⟩
        · exact ⟨n, subset_rfl, fun q hq ↦ ⟨hq.1.trans h, hn⟩⟩
      · exact ⟨n, subset_rfl, fun q hq ↦ absurd hq.2 hk⟩
    · exact ⟨k, fun q hq ↦ absurd hq.2 hn, subset_rfl⟩
  have e (p : ℝ≥0 × Ω) : ∫⁻ q in {q : ℝ≥0 × K | q.1 < p.1}, F q.1 p.2 q.2 ∂ξ p.2 =
      ⨆ n, (Set.Ioi (d n) ×ˢ (Set.univ : Set Ω)).indicator
        (fun p ↦ ∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ d n}, F q.1 p.2 q.2 ∂ξ p.2) p := by
    rw [hU, setLIntegral_iUnion_of_directed _ (hd p.1)]
    refine iSup_congr fun n ↦ ?_
    by_cases h : d n < p.1
    · rw [Set.indicator_of_mem (show p ∈ Set.Ioi (d n) ×ˢ (Set.univ : Set Ω) from ⟨h, trivial⟩)]
      simp only [h, and_true]
    · rw [Set.indicator_of_notMem (show p ∉ Set.Ioi (d n) ×ˢ (Set.univ : Set Ω) from fun h' ↦ h h'.1)]
      simp [h]
  simp only [e]
  refine Measurable.iSup fun n ↦ measurable_of_Ioi fun a ↦ ?_
  have e2 : (Set.Ioi (d n) ×ˢ (Set.univ : Set Ω)).indicator
      (fun p ↦ ∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ d n}, F q.1 p.2 q.2 ∂ξ p.2) ⁻¹' Set.Ioi a =
      Set.Ioi (d n) ×ˢ {ω | a < ∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ d n}, F q.1 ω q.2 ∂ξ ω} := by
    ext p
    by_cases h : d n < p.1
    · simp [h]
    · simp [h]
  rw [e2]
  exact measurableSet_predictable_Ioi_prod
    (measurable_setLIntegral_le_of_isAdaptedMeasure hξ had hF (d n) measurableSet_Ioi)

omit [Bornology K] [LocalizedSpace K] in
/-- A predictable process, as a process on marks. -/
theorem isPredictableOnMarks_of_measurable {E : Type*} [MeasurableSpace E] {H : ℝ≥0 → Ω → E}
    (hH : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ H p.1 p.2) : IsPredictableOnMarks (S := K) 𝓕 fun t ω _ ↦ H t ω :=
  hH.comp (@measurable_fst _ _ 𝓕.predictable _)

/-- For a predictable `ξ'` and a predictable `G ≥ 0`, the integral of `G` up to the time `t` is
predictable. -/
theorem measurable_predictable_setLIntegral_le {ξ' : Ω → Measure (ℝ≥0 × K)} (hξ' : IsMarkedRandomMeasure ξ')
    (hp : IsPredictableMeasure 𝓕 ξ') {G : ℝ≥0 → Ω → K → ℝ≥0∞} (hG : IsPredictableOnMarks 𝓕 G) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ ∫⁻ q in {q : ℝ≥0 × K | q.1 ≤ p.1}, G q.1 p.2 q.2 ∂ξ' p.2 := by
  have h := Kallenberg.measurable_predictable_weightedMeasure hξ' hp hG MeasurableSet.univ
  refine (congrArg (@Measurable (ℝ≥0 × Ω) ℝ≥0∞ 𝓕.predictable _) (funext fun p ↦ ?_)).mp h
  rw [weightedMeasure, withDensity_apply _ (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine setLIntegral_congr ?_
  refine (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun q hq ↦ ?_) measure_empty
    exact absurd hq.1.1.2 hq.2
  · refine measure_mono_null (fun q hq ↦ ?_) (hξ'.measure_zero p.2)
    refine ⟨?_, trivial⟩
    by_contra h0
    exact hq.2 ⟨⟨pos_iff_ne_zero.2 h0, hq.1⟩, trivial⟩

end Predictability

/-! ### Compensators -/

section Compensators

variable {Ω K : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] [MeasurableSpace K] [Bornology K] [LocalizedSpace K] {ξ ξ' : Ω → Measure (ℝ≥0 × K)}

omit [LocalizedSpace K] in
/-- [kallenberg2021], before Theorem 10.21: a random measure on `(0, ∞) × K` that has a compensator
is locally integrable. -/
theorem isLocallyIntegrableMeasure_of_isCompensatorMeasure (h𝓕 : 𝓕.IsCompleteFor P)
    (hc : IsCompensatorMeasure 𝓕 P ξ ξ') : IsLocallyIntegrableMeasure 𝓕 P ξ := fun B hB hb ↦
  hasLocallyIntegrableLimit_of_isCompensator h𝓕
    (Kallenberg.isIncreasingProcess_markProcess hc.source
      (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc) hB hb) (hc.isCompensator B hB hb)

/-- [kallenberg2021], before Theorem 10.21: `E ∫ V dξ = E ∫ V dξ'` for the compensator `ξ'` of `ξ`
and every predictable `V ≥ 0`. -/
theorem lintegral_markedLIntegral_eq_of_isCompensatorMeasure (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    {V : ℝ≥0 → Ω → K → ℝ≥0∞} (hV : IsPredictableOnMarks 𝓕 V) :
    ∫⁻ ω, markedLIntegral V ξ ω ∂P = ∫⁻ ω, markedLIntegral V ξ' ω ∂P :=
  (Kallenberg.isCompensatorMeasure_iff_lintegral_eq h𝓕 hc.source
    (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc)
    (isLocallyIntegrableMeasure_of_isCompensatorMeasure h𝓕 hc) hc.isMarkedRandomMeasure
    (Kallenberg.Internal.Discounted.isPredictableMeasure_of_isCompensatorMeasure hc)).1 hc V hV

/-- [kallenberg2021], Theorem 10.17 (iii), with marks: if the projection of `ξ` on `(0, ∞)` is
quasi-left-continuous, then almost surely the compensator of `ξ` gives no mass to the sets
`{t} × K`. -/
theorem ae_forall_measure_singleton_prod_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ξ')
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst) : ∀ᵐ ω ∂P, ∀ t, ξ' ω ({t} ×ˢ Set.univ) = 0 := by
  have hfst {ζ : Ω → Measure (ℝ≥0 × K)} (n : ℕ) (ω : Ω) {B : Set ℝ≥0} (hB : MeasurableSet B) :
      ((ζ ω).restrict (Set.univ ×ˢ LocalizedSpace.seq K n)).fst B = ζ ω (B ×ˢ LocalizedSpace.seq K n) := by
    rw [Measure.fst_apply hB, Measure.restrict_apply (measurable_fst hB)]
    congr 1
    ext p
    simp
  have htime {ζ : Ω → Measure (ℝ≥0 × K)} (hζ : IsMarkedRandomMeasure ζ) (n : ℕ) :
      IsTimeRandomMeasure fun ω ↦ ((ζ ω).restrict (Set.univ ×ˢ LocalizedSpace.seq K n)).fst := by
    refine ⟨Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
    · simp only [hfst n _ hB]
      exact (Measure.measurable_coe (hB.prod (LocalizedSpace.measurableSet_seq n))).comp hζ.measurable
    · rw [hfst n _ (measurableSet_singleton 0)]
      exact measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hζ.measure_zero ω)
    · rw [Measure.isBoundedlyFinite_iff_measurable]
      intro B hB hb
      rw [hfst n _ hB]
      exact (hζ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (hb.prod (LocalizedSpace.isBounded_seq n))
  have hmass (ζ : Ω → Measure (ℝ≥0 × K)) (n : ℕ) :
      massProcess (fun ω ↦ ((ζ ω).restrict (Set.univ ×ˢ LocalizedSpace.seq K n)).fst) =
        markProcess ζ (LocalizedSpace.seq K n) := by
    funext t ω
    rw [massProcess, markProcess, hfst n ω measurableSet_Ioc]
  have hcont (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ markProcess ξ' (LocalizedSpace.seq K n) t ω := by
    have h := (Kallenberg.isCompensator_diffuse_part_and_iff h𝓕 (htime hc.source n) (by
      rw [hmass]
      exact Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc _
        (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)) (htime hc.isMarkedRandomMeasure n) (by
      rw [hmass, hmass]
      exact hc.isCompensator _ (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n))).2.1 (by
      intro τ hτ
      filter_upwards [hql τ hτ] with ω hω t ht
      have h1 := hω t ht
      rw [hfst n ω (measurableSet_singleton t)]
      rw [Measure.fst_apply (measurableSet_singleton t)] at h1
      exact measure_mono_null (fun p hp ↦ hp.1) h1)
    rwa [hmass] at h
  filter_upwards [ae_all_iff.2 hcont] with ω hω t
  have hU : ({t} ×ˢ Set.univ : Set (ℝ≥0 × K)) = ⋃ n, {t} ×ˢ LocalizedSpace.seq K n := by
    rw [← Set.prod_iUnion, LocalizedSpace.iUnion_seq]
  rw [hU]
  refine measure_iUnion_null fun n ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hc.isMarkedRandomMeasure.measure_zero ω)
  have ht0 : 0 < t := pos_iff_ne_zero.2 ht
  have hfin (s : ℝ≥0) : ξ' ω (Set.Ioc 0 s ×ˢ LocalizedSpace.seq K n) ≠ ∞ :=
    ((hc.isMarkedRandomMeasure.isBoundedlyFinite ω).measure_lt_top_of_isBounded
      ((Metric.isBounded_Ioc 0 s).prod (LocalizedSpace.isBounded_seq n))).ne
  have hsing : ξ' ω ({t} ×ˢ LocalizedSpace.seq K n) ≠ ∞ :=
    ne_top_of_le_ne_top (hfin t) (measure_mono (Set.prod_mono (Set.singleton_subset_iff.2 ⟨ht0, le_rfl⟩) subset_rfl))
  have hle (s : ℝ≥0) (hs : s < t) : (ξ' ω ({t} ×ˢ LocalizedSpace.seq K n)).toReal +
      markProcess ξ' (LocalizedSpace.seq K n) s ω ≤ markProcess ξ' (LocalizedSpace.seq K n) t ω := by
    rw [markProcess, markProcess, ← ENNReal.toReal_add hsing (hfin s), ← measure_union _
      (measurableSet_Ioc.prod (LocalizedSpace.measurableSet_seq n))]
    · refine ENNReal.toReal_mono (hfin t) (measure_mono ?_)
      rintro p (hp | hp)
      · exact ⟨by rw [show p.1 = t from hp.1]; exact ⟨ht0, le_rfl⟩, hp.2⟩
      · exact ⟨⟨hp.1.1, hp.1.2.trans hs.le⟩, hp.2⟩
    · rw [Set.disjoint_left]
      intro p hp hp'
      exact (hp'.1.2.trans_lt hs).ne hp.1
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have hlim : Tendsto (fun s ↦ (ξ' ω ({t} ×ˢ LocalizedSpace.seq K n)).toReal +
      markProcess ξ' (LocalizedSpace.seq K n) s ω) (𝓝[<] t) (𝓝 ((ξ' ω ({t} ×ˢ LocalizedSpace.seq K n)).toReal +
      markProcess ξ' (LocalizedSpace.seq K n) t ω)) := ((hω n).tendsto t).mono_left nhdsWithin_le_nhds |>.const_add _
  have h1 := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun s hs ↦ hle s hs)
  have h2 : (ξ' ω ({t} ×ˢ LocalizedSpace.seq K n)).toReal = 0 :=
    le_antisymm (by linarith) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 h2).resolve_right hsing

end Compensators

end Kallenberg.Internal.BrownianCalculus
