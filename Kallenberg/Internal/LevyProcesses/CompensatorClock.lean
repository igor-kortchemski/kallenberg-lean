/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Indicator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.PredictablePoissonMapping
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Reduction to a unit rate Poisson process by the clock of the compensator

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`.

* `continuous_clock`, `monotone_clock`, `coe_clock`: the clock `t ↦ ρ (0, t]` of a measure without
  atoms, finite on bounded sets.
* `map_clock_eq_restrict`, `map_clock_eq_lebesgue`: the image of `ρ` under its clock is Lebesgue
  measure on `[0, ρ (0, ∞)]`.
* `clock_le_iff_le_inverseClock`: the clock and the inverse clock.
* `isPoissonProcess_map_clock`, `ae_map_clock_Iic_eq_inverseClock`: the two results for random
  measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### The clock of a fixed measure -/

section Deterministic

variable {ρ : Measure ℝ≥0}

/-- The mass of `(0, t]` is finite, for a measure that is finite on bounded sets. -/
theorem measure_Ioc_zero_ne_top (hfin : ρ.IsBoundedlyFinite) (t : ℝ≥0) : ρ (Set.Ioc 0 t) ≠ ∞ :=
  (hfin.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)).ne

/-- For a measure that is finite on bounded sets, the clock loses nothing: its value, seen in
`[0, ∞]`, is `ρ (0, t]`. -/
theorem coe_clock (hfin : ρ.IsBoundedlyFinite) (t : ℝ≥0) : (Measure.clock ρ t : ℝ≥0∞) = ρ (Set.Ioc 0 t) :=
  ENNReal.coe_toNNReal (measure_Ioc_zero_ne_top hfin t)

/-- The clock starts from `0`. -/
theorem clock_zero (ρ : Measure ℝ≥0) : Measure.clock ρ 0 = 0 := by
  simp [Measure.clock]

/-- The clock of a measure that is finite on bounded sets is nondecreasing. -/
theorem monotone_clock (hfin : ρ.IsBoundedlyFinite) : Monotone (Measure.clock ρ) := fun _ t hst ↦
  ENNReal.toNNReal_mono (measure_Ioc_zero_ne_top hfin t) (measure_mono (Set.Ioc_subset_Ioc_right hst))

/-- The clock of a measure that is finite on bounded sets is measurable. -/
theorem measurable_clock (hfin : ρ.IsBoundedlyFinite) : Measurable (Measure.clock ρ) := (monotone_clock hfin).measurable

/-- The clock of a measure without atoms that is finite on bounded sets is continuous. -/
theorem continuous_clock (hfin : ρ.IsBoundedlyFinite) (hρ : ∀ s, ρ {s} = 0) : Continuous (Measure.clock ρ) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  refine (ENNReal.tendsto_toNNReal (measure_Ioc_zero_ne_top hfin t)).comp ?_
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 t) measurableSet_Ioc (fun _ ↦ measurableSet_Ioc)
    (B := Set.Ioc 0 (t + 1)) measurableSet_Ioc (measure_Ioc_zero_ne_top hfin _) ?_ ?_
  · filter_upwards [Iic_mem_nhds (lt_add_one t)] with s hs
    exact Set.Ioc_subset_Ioc_right hs
  · have hne : ∀ᵐ x ∂ρ, x ≠ t := by
      rw [ae_iff]
      simpa using hρ t
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [Ioi_mem_nhds h] with s hs
      exact ⟨fun hx' ↦ ⟨hx'.1, h.le⟩, fun hx' ↦ ⟨hx'.1, le_of_lt hs⟩⟩
    · filter_upwards [Iio_mem_nhds h] with s hs
      exact ⟨fun hx' ↦ absurd hx'.2 (not_le.2 hs), fun hx' ↦ absurd hx'.2 (not_le.2 h)⟩

/-- A measure without mass at `0` gives the same mass to `[0, t]` and `(0, t]`. -/
theorem measure_Iic_eq_measure_Ioc (h0 : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
  refine le_antisymm ?_ (measure_mono fun x hx ↦ hx.2)
  calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun x hx ↦ by
        rcases eq_or_ne x 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨pos_iff_ne_zero.2 h, hx⟩
    _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
    _ = ρ (Set.Ioc 0 t) := by rw [h0, zero_add]

/-- If the clock stays at most `a`, then the total mass is at most `a`. -/
private lemma measure_univ_le_of_clock_le (hfin : ρ.IsBoundedlyFinite) (h0 : ρ {0} = 0) {a : ℝ≥0}
    (h : ∀ s, Measure.clock ρ s ≤ a) : ρ Set.univ ≤ a := by
  refine le_of_tendsto (tendsto_measure_Iic_atTop ρ) (Eventually.of_forall fun s ↦ ?_)
  rw [measure_Iic_eq_measure_Ioc h0, ← coe_clock hfin]
  exact ENNReal.coe_le_coe.2 (h s)

/-- The set where the clock is at most `a` has the mass `min a (ρ (0, ∞))`. -/
private lemma measure_clock_le (hfin : ρ.IsBoundedlyFinite) (hρ : ∀ s, ρ {s} = 0) (a : ℝ≥0) :
    ρ {s | Measure.clock ρ s ≤ a} = min (a : ℝ≥0∞) (ρ Set.univ) := by
  by_cases h : ∀ s, Measure.clock ρ s ≤ a
  · rw [min_eq_right (measure_univ_le_of_clock_le hfin (hρ 0) h)]
    congr 1
    exact Set.eq_univ_of_forall h
  · push Not at h
    obtain ⟨s₀, hs₀⟩ := h
    have hcont := continuous_clock hfin hρ
    have hmono := monotone_clock hfin
    have hcomp : IsCompact {s | Measure.clock ρ s ≤ a} := by
      refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := s₀)).of_isClosed_subset (isClosed_le hcont continuous_const) fun s hs ↦ ?_
      exact ⟨zero_le, (hmono.reflect_lt (lt_of_le_of_lt hs hs₀)).le⟩
    obtain ⟨q, hq, hqmax⟩ := hcomp.exists_isGreatest ⟨0, by simp [clock_zero]⟩
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s₀) hcont.continuousOn
      (show a ∈ Set.Icc (Measure.clock ρ 0) (Measure.clock ρ s₀) from ⟨by simp [clock_zero], hs₀.le⟩)
    have hqa : Measure.clock ρ q = a := le_antisymm hq (hr ▸ hmono (hqmax hr.le))
    have hset : {s | Measure.clock ρ s ≤ a} = Set.Iic q := by
      ext s
      exact ⟨fun hs ↦ hqmax hs, fun hs ↦ (hmono hs).trans hq⟩
    rw [hset, measure_Iic_eq_measure_Ioc (hρ 0), ← coe_clock hfin, hqa, min_eq_left]
    rw [← hqa, coe_clock hfin]
    exact measure_mono (Set.subset_univ _)

/-- The image of a measure `ρ` without atoms, finite on bounded sets, under its clock `t ↦ ρ (0, t]`
is Lebesgue measure on the interval `[0, ρ (0, ∞)]`, which is `ℝ₊` if `ρ` is infinite. -/
theorem map_clock_eq_restrict (hfin : ρ.IsBoundedlyFinite) (hρ : ∀ s, ρ {s} = 0) :
    ρ.map (Measure.clock ρ) = lebesgueNNReal.restrict {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ρ Set.univ} := by
  have hl (a : ℝ≥0) : ρ.map (Measure.clock ρ) (Set.Iic a) = min (a : ℝ≥0∞) (ρ Set.univ) := by
    rw [Measure.map_apply (measurable_clock hfin) measurableSet_Iic]
    exact measure_clock_le hfin hρ a
  refine Kallenberg.Internal.JumpProcess.measure_ext_of_Iic (fun a ↦ ?_) fun a ↦ ?_
  · rw [hl]
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  · rw [hl, Measure.restrict_apply measurableSet_Iic]
    rcases eq_or_ne (ρ Set.univ) ∞ with h | h
    · simp [h, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    · have hset : Set.Iic a ∩ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ρ Set.univ} = Set.Iic (min a (ρ Set.univ).toNNReal) := by
        ext t
        rw [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iic, Set.mem_ofPred_eq, le_min_iff, ← ENNReal.coe_le_coe (q := (ρ Set.univ).toNNReal),
          ENNReal.coe_toNNReal h]
      rw [hset, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, ENNReal.coe_min, ENNReal.coe_toNNReal h]

/-- The image of an infinite measure without atoms, finite on bounded sets, under its clock is
Lebesgue measure on `ℝ₊`. -/
theorem map_clock_eq_lebesgue (hfin : ρ.IsBoundedlyFinite) (hρ : ∀ s, ρ {s} = 0) (hinf : ρ Set.univ = ∞) :
    ρ.map (Measure.clock ρ) = lebesgueNNReal := by
  rw [map_clock_eq_restrict hfin hρ, hinf]
  simp

/-- For an infinite measure without atoms, finite on bounded sets, the clock at `s` is at most `t`
iff `s` is at most the inverse clock at `t`. -/
theorem clock_le_iff_le_inverseClock (hfin : ρ.IsBoundedlyFinite) (hρ : ∀ s, ρ {s} = 0) (hinf : ρ Set.univ = ∞) (s t : ℝ≥0) :
    Measure.clock ρ s ≤ t ↔ s ≤ Measure.inverseClock ρ t := by
  have hmono := monotone_clock hfin
  have hset : {x : ℝ≥0 | 0 < x ∧ (t : ℝ≥0∞) < ρ (Set.Ioc 0 x)} = {x | t < Measure.clock ρ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← coe_clock hfin, ENNReal.coe_lt_coe]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨pos_iff_ne_zero.2 ?_, h⟩⟩
    rintro rfl
    simp [clock_zero] at h
  have hne : {x | t < Measure.clock ρ x}.Nonempty := by
    by_contra hempty
    have h := measure_univ_le_of_clock_le hfin (hρ 0) (a := t) fun x ↦ not_lt.1 fun hx ↦ hempty ⟨x, hx⟩
    rw [hinf] at h
    exact ENNReal.coe_ne_top (top_le_iff.1 h)
  rw [Measure.inverseClock, hset, le_csInf_iff (OrderBot.bddBelow _) hne]
  refine ⟨fun h x hx ↦ (hmono.reflect_lt (lt_of_le_of_lt h hx)).le, fun h ↦ not_lt.1 fun hts ↦ ?_⟩
  obtain ⟨v, htv, hvs⟩ := exists_between hts
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ s) (continuous_clock hfin hρ).continuousOn
    (show v ∈ Set.Icc (Measure.clock ρ 0) (Measure.clock ρ s) from ⟨by simp [clock_zero], hvs.le⟩)
  have hsx : s ≤ x := h x (by rw [Set.mem_ofPred_eq, hx]; exact htv)
  exact absurd (hmono hsx) (not_le.2 (hx ▸ hvs))

/-- Let `ρ` be an infinite measure without atoms, finite on bounded sets. The image under the clock
of `ρ` of a measure `μ` without mass at `0` has the mass `μ (0, Y_t]` on `[0, t]`, where `Y` is the
inverse clock. -/
theorem map_clock_Iic_eq_inverseClock (hfin : ρ.IsBoundedlyFinite) (hρ : ∀ s, ρ {s} = 0) (hinf : ρ Set.univ = ∞)
    {μ : Measure ℝ≥0} (hμ : μ {0} = 0) (t : ℝ≥0) :
    μ.map (Measure.clock ρ) (Set.Iic t) = μ (Set.Ioc 0 (Measure.inverseClock ρ t)) := by
  rw [Measure.map_apply (measurable_clock hfin) measurableSet_Iic, ← measure_Iic_eq_measure_Ioc hμ]
  congr 1
  ext s
  exact clock_le_iff_le_inverseClock hfin hρ hinf s t

end Deterministic

/-! ### The clock of a compensator -/

section Random

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {ξ ξh : Ω → Measure ℝ≥0}

/-- The clock of a compensator is a predictable process. -/
theorem measurable_predictable_clock (hξ : IsTimeCompensator 𝓕 P ξ ξh) :
    Measurable[𝓕.predictable] (Function.uncurry fun (t : ℝ≥0) ω ↦ Measure.clock (ξh ω) t) := by
  have h : (Function.uncurry fun (t : ℝ≥0) ω ↦ Measure.clock (ξh ω) t) =
      fun p ↦ (Function.uncurry (massProcess ξh) p).toNNReal := by
    funext p
    simp [Function.uncurry, massProcess, Measure.clock, ENNReal.toReal]
  rw [h]
  exact measurable_real_toNNReal.comp hξ.isCompensator.isPredictable.measurable

variable [IsProbabilityMeasure P]

/-- A random measure on `(0, ∞)` with a compensator, seen as a random measure on `(0, ∞) × S` where
`S` has one point. -/
theorem isCompensatorMeasure_map_unit (hξ : IsTimeCompensator 𝓕 P ξ ξh) :
    IsCompensatorMeasure 𝓕 P (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) fun ω ↦ (ξh ω).map fun t ↦ (t, ()) :=
  (Kallenberg.isTimeRandomMeasure_iff_unit ξ ξh).2.2.1 ⟨hξ.source, hξ.isTimeRandomMeasure, hξ.isCompensator⟩

/-- The map `t ↦ (t, ())` is measurable. -/
lemma measurable_prodMk_unit : Measurable fun t : ℝ≥0 ↦ (t, ()) := measurable_id.prodMk measurable_const

/-- The projection on the times of the image of a measure under `t ↦ (t, ())` is the measure itself.
-/
lemma fst_map_prodMk_unit (μ : Measure ℝ≥0) : (μ.map fun t ↦ (t, ())).fst = μ := by
  rw [Measure.fst, Measure.map_map measurable_fst measurable_prodMk_unit]
  exact Measure.map_id

/-- A simple point process on `(0, ∞)` with a compensator is a marked point process, for a space of
marks with one point. -/
theorem isMarkedPointProcess_map_unit (hξ : IsTimeCompensator 𝓕 P ξ ξh) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    IsMarkedPointProcess (fun ω ↦ (ξ ω).map fun t ↦ (t, ())) P where
  measurable := (isCompensatorMeasure_map_unit hξ).source.measurable
  ae_isBoundedlyFinite := Eventually.of_forall (isCompensatorMeasure_map_unit hξ).source.isBoundedlyFinite
  ae_isPointMeasure := by
    filter_upwards [hsimple] with ω hω B hB hb
    rw [Measure.map_apply measurable_prodMk_unit hB]
    refine hω.1 _ (measurable_prodMk_unit hB) (hb.image_fst.subset ?_)
    exact fun t ht ↦ ⟨(t, ()), ht, rfl⟩
  ae_le_one := by
    filter_upwards [hsimple] with ω hω s
    rw [Measure.map_apply measurable_prodMk_unit ((measurableSet_singleton s).prod MeasurableSet.univ)]
    have hset : (fun t : ℝ≥0 ↦ (t, ())) ⁻¹' ({s} ×ˢ Set.univ) = {s} := by
      ext t
      simp
    rw [hset]
    rcases hω.2 s with h | h <;> simp [h]

variable [𝓕.IsRightContinuous]

/-- The compensator of a quasi-left-continuous random measure on `(0, ∞)` has almost surely no
atoms: one implication of [kallenberg2021], Theorem 10.17 (iii). -/
theorem ae_forall_compensator_singleton_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) (hξ : IsTimeCompensator 𝓕 P ξ ξh)
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ) : ∀ᵐ ω ∂P, ∀ s, ξh ω {s} = 0 := by
  have hloc : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  have h := Kallenberg.Internal.BrownianCalculus.ae_forall_measure_singleton_prod_eq_zero h𝓕 (isCompensatorMeasure_map_unit hξ)
    (by simpa only [fst_map_prodMk_unit] using hql)
  filter_upwards [h] with ω hω s
  have hs := hω s
  rw [Measure.map_apply measurable_prodMk_unit ((measurableSet_singleton s).prod MeasurableSet.univ)] at hs
  refine measure_mono_null ?_ hs
  rintro _ rfl
  exact ⟨rfl, trivial⟩

/-- [kallenberg2021], after Theorem 15.15: a simple, quasi-left-continuous point process `ξ` on
`(0, ∞)`, with a compensator `ξh` such that `ξh (0, ∞) = ∞` almost surely, is a unit rate Poisson
process on the time scale given by the compensator: the image of `ξ` under the clock `t ↦ ξh (0, t]`
is a Poisson process on `ℝ₊` with rate `1`. -/
theorem isPoissonProcess_map_clock (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure ℝ≥0} (hξ : IsTimeCompensator 𝓕 P ξ ξh)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ)
    (hunbdd : ∀ᵐ ω ∂P, ξh ω Set.univ = ∞) :
    IsPoissonProcess (fun ω ↦ (ξ ω).map (Measure.clock (ξh ω))) lebesgueNNReal P := by
  have hloc : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  have hsf : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hmap (μ : Measure ℝ≥0) (ω : Ω) :
      (μ.map fun t ↦ (t, ())).map (fun p : ℝ≥0 × Unit ↦ Measure.clock (ξh ω) p.1) = μ.map (Measure.clock (ξh ω)) :=
    Measure.map_map ((measurable_clock (hξ.isTimeRandomMeasure.isBoundedlyFinite ω)).comp measurable_fst)
      measurable_prodMk_unit
  have hY : IsPredictableOnMarks 𝓕 fun t ω (_ : Unit) ↦ Measure.clock (ξh ω) t :=
    (measurable_predictable_clock hξ).comp (@measurable_fst _ _ 𝓕.predictable _)
  have h := isPoissonProcess_map_of_map_compensator_eq h𝓕 (isMarkedPointProcess_map_unit hξ hsimple)
    (isCompensatorMeasure_map_unit hξ) (by simpa only [fst_map_prodMk_unit] using hql) hY (μ := lebesgueNNReal) (by
      filter_upwards [ae_forall_compensator_singleton_eq_zero h𝓕 hξ hql, hunbdd] with ω hω hinf
      rw [hmap]
      exact map_clock_eq_lebesgue (hξ.isTimeRandomMeasure.isBoundedlyFinite ω) hω hinf)
  simpa only [hmap] using h

/-- [kallenberg2021], Corollary 15.16, the role of the inverse clock
`Y_t = inf {s > 0 ; ξh (0, s] > t}`: almost surely, for all `t`, the image of `ξ` under the clock
has the mass `ξ (0, Y_t]` on `[0, t]`. So the counting process of the unit rate Poisson process is
`ξ` taken at the inverse clock. -/
theorem ae_map_clock_Iic_eq_inverseClock (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : Ω → Measure ℝ≥0}
    (hξ : IsTimeCompensator 𝓕 P ξ ξh) (hql : IsQuasiLeftContinuousMeasure 𝓕 P ξ) (hunbdd : ∀ᵐ ω ∂P, ξh ω Set.univ = ∞) :
    ∀ᵐ ω ∂P, ∀ t, (ξ ω).map (Measure.clock (ξh ω)) (Set.Iic t) = ξ ω (Set.Ioc 0 (Measure.inverseClock (ξh ω) t)) := by
  filter_upwards [ae_forall_compensator_singleton_eq_zero h𝓕 hξ hql, hunbdd] with ω hω hinf t
  exact map_clock_Iic_eq_inverseClock (hξ.isTimeRandomMeasure.isBoundedlyFinite ω) hω hinf (hξ.source.measure_zero ω) t

end Random

end Kallenberg.Internal.LevyProcesses
