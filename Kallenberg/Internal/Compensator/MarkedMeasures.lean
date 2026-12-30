/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.AtTopBotIxx

/-! # Auxiliary results: the definitions for marked random measures

Lemmas for the proofs of the statements of `Kallenberg.Compensator.PredictableCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]

/-- A bounded subset of `ℝ≥0` is contained in some interval `[0, t]`. -/
private lemma exists_Icc_subset_of_isBounded {A : Set ℝ≥0} (hA : Bornology.IsBounded A) :
    ∃ t : ℝ≥0, A ⊆ Set.Icc 0 t := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ≥0)).1 hA
  refine ⟨NNReal.mk (max r 0) (le_max_right r 0), ?_⟩
  intro x hx
  have hxr : x ∈ Metric.closedBall (0 : ℝ≥0) r := hr hx
  rw [Metric.mem_closedBall, NNReal.dist_eq] at hxr
  simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg x)] at hxr
  refine Set.mem_Icc.mpr ⟨zero_le, ?_⟩
  change (x : ℝ) ≤ max r 0
  exact hxr.trans (le_max_left r 0)

omit [MeasurableSpace S] in
/-- A product of `[0, t]` with a bounded set is bounded. -/
private lemma isBounded_Icc_prod [Bornology S] (t : ℝ≥0) {B : Set S} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (Set.Icc 0 t ×ˢ B) :=
  (Metric.isBounded_Icc (0 : ℝ≥0) t).prod hB

omit [MeasurableSpace S] in
/-- A product of `(0, t]` with a bounded set is bounded. -/
private lemma isBounded_Ioc_prod [Bornology S] (t : ℝ≥0) {B : Set S} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (Set.Ioc 0 t ×ˢ B) :=
  (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hB

/-- A random measure on `(0, ∞) × S` is a kernel from `Ω` to `ℝ≥0 × S` without mass on `{0} × S`,
and finite on every `[0, t] × B` with `B` bounded. -/
theorem isMarkedRandomMeasure_iff_kernel [Bornology S] [LocalizedSpace S]
    (ξ : Ω → Measure (ℝ≥0 × S)) :
    IsMarkedRandomMeasure ξ ↔ (∃ κ : Kernel Ω (ℝ≥0 × S), ∀ ω, κ ω = ξ ω) ∧
      (∀ ω, ξ ω ({0} ×ˢ Set.univ) = 0) ∧
        ∀ ω (t : ℝ≥0) B, MeasurableSet B → Bornology.IsBounded B →
          ξ ω (Set.Icc 0 t ×ˢ B) < ∞ := by
  constructor
  · intro hξ
    refine ⟨⟨⟨ξ, hξ.measurable⟩, fun _ ↦ rfl⟩, hξ.measure_zero, ?_⟩
    intro ω t B _ hb
    exact (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (isBounded_Icc_prod t hb)
  · rintro ⟨⟨κ, hκ⟩, hzero, hfin⟩
    refine ⟨?_, hzero, ?_⟩
    · rw [show ξ = κ from funext fun ω ↦ (hκ ω).symm]
      exact κ.measurable
    · intro ω
      rw [Measure.isBoundedlyFinite_iff_measurable]
      intro C _ hCbdd
      have hfst := hCbdd.image_fst
      have hsnd := hCbdd.image_snd
      obtain ⟨t, ht⟩ := exists_Icc_subset_of_isBounded hfst
      obtain ⟨n, hn⟩ := LocalizedSpace.exists_subset_seq hsnd
      refine (measure_mono ?_).trans_lt
        (hfin ω t (LocalizedSpace.seq S n) (LocalizedSpace.measurableSet_seq n)
          (LocalizedSpace.isBounded_seq n))
      intro p hp
      exact ⟨ht ⟨p, hp, rfl⟩, hn ⟨p, hp, rfl⟩⟩

/-- A random measure on `(0, ∞) × S` is a random element of the space of locally finite measures on
`ℝ≥0 × S`, without mass on `{0} × S`. -/
theorem isMarkedRandomMeasure_iff_exists_boundedlyFiniteMeasure [Bornology S] [LocalizedSpace S]
    (ξ : Ω → Measure (ℝ≥0 × S)) :
    IsMarkedRandomMeasure ξ ↔
      (∃ ζ : Ω → BoundedlyFiniteMeasure (ℝ≥0 × S), Measurable ζ ∧
        ∀ ω, (ζ ω).toMeasure = ξ ω) ∧
        ∀ ω, ξ ω ({0} ×ˢ Set.univ) = 0 := by
  constructor
  · intro hξ
    let ζ : Ω → BoundedlyFiniteMeasure (ℝ≥0 × S) := fun ω ↦ ⟨ξ ω, hξ.isBoundedlyFinite ω⟩
    refine ⟨⟨ζ, ?_, fun ω ↦ rfl⟩, hξ.measure_zero⟩
    rw [BoundedlyFiniteMeasure.measurable_iff]
    exact fun B hB _ ↦ (Measure.measurable_coe hB).comp hξ.measurable
  · rintro ⟨⟨ζ, hζmeas, hζeq⟩, hzero⟩
    have hξmeas : Measurable ξ := by
      rw [show ξ = fun ω ↦ (ζ ω).toMeasure from funext fun ω ↦ (hζeq ω).symm]
      exact BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp hζmeas
    refine ⟨hξmeas, hzero, fun ω ↦ ?_⟩
    rw [← hζeq ω]
    exact (ζ ω).2

/-- The measure of the strip `(0, t] × B`, for bounded measurable `B`, is right-continuous in `t`.
-/
private lemma measure_Ioc_prod_rightContinuous [Bornology S] {μ : Measure (ℝ≥0 × S)}
    (hμ : μ.IsBoundedlyFinite) {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    ∀ t0 : ℝ≥0,
      ContinuousWithinAt (fun t : ℝ≥0 ↦ (μ (Set.Ioc 0 t ×ˢ B)).toReal) (Set.Ioi t0) t0 := by
  intro t0
  have hT : Tendsto (fun t : ℝ≥0 ↦ μ (Set.Ioc 0 t ×ˢ B)) (𝓝[>] t0)
      (𝓝 (μ (Set.Ioc 0 t0 ×ˢ B))) := by
    rw [← tendsto_comp_coe_Ioi_atBot (a := t0) (Order.IsPredPrelimit.of_dense t0)]
    have hinter : (⋂ x : Set.Ioi t0, Set.Ioc 0 (x : ℝ≥0) ×ˢ B) = Set.Ioc 0 t0 ×ˢ B := by
      ext p
      constructor
      · intro hp
        have hmem : ∀ x : Set.Ioi t0, p ∈ Set.Ioc 0 (x : ℝ≥0) ×ˢ B := Set.mem_iInter.mp hp
        have hpB : p.2 ∈ B := (hmem ⟨t0 + 1, lt_add_one t0⟩).2
        have hp0 : 0 < p.1 := (hmem ⟨t0 + 1, lt_add_one t0⟩).1.1
        have hp1e : p.1 ≤ t0 := by
          by_contra h
          have hlt : t0 < p.1 := lt_of_not_ge h
          obtain ⟨n, htn, hnp⟩ := exists_between hlt
          exact not_le_of_gt hnp (hmem ⟨n, htn⟩).1.2
        exact ⟨⟨hp0, hp1e⟩, hpB⟩
      · intro hp
        apply Set.mem_iInter.mpr
        intro x
        exact ⟨⟨hp.1.1, le_trans hp.1.2 (le_of_lt x.2)⟩, hp.2⟩
    have hfin : ∃ x : Set.Ioi t0, μ (Set.Ioc 0 (x : ℝ≥0) ×ˢ B) ≠ ∞ := by
      refine ⟨⟨t0 + 1, lt_add_one t0⟩, ?_⟩
      exact (hμ.measure_lt_top_of_isBounded (isBounded_Ioc_prod (t0 + 1) hb)).ne
    have hmono : Monotone fun x : Set.Ioi t0 ↦ Set.Ioc 0 (x : ℝ≥0) ×ˢ B := by
      intro x y hxy
      exact Set.prod_mono (Set.Ioc_subset_Ioc_right hxy) subset_rfl
    have h := tendsto_measure_iInter_atBot
      (μ := μ) (s := fun x : Set.Ioi t0 ↦ Set.Ioc 0 (x : ℝ≥0) ×ˢ B)
      (fun x ↦ (measurableSet_Ioc.prod hB).nullMeasurableSet) hmono hfin
    simpa [Function.comp_def, hinter] using h
  have hfin0 : μ (Set.Ioc 0 t0 ×ˢ B) ≠ ∞ :=
    (hμ.measure_lt_top_of_isBounded (isBounded_Ioc_prod t0 hb)).ne
  exact (ENNReal.tendsto_toReal hfin0).comp hT

/-- For an adapted random measure `ξ` on `(0, ∞) × S` and a bounded `B`, the process `ξ_t B` is an
increasing process. -/
theorem isIncreasingProcess_markProcess [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    IsIncreasingProcess 𝓕 (markProcess ξ B) := by
  refine ⟨hadapted B hB hb, ?_, ?_, ?_⟩
  · intro ω
    simp [markProcess]
  · intro ω s t hst
    have hfin : ξ ω (Set.Ioc 0 t ×ˢ B) ≠ ∞ :=
      (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (isBounded_Ioc_prod t hb) |>.ne
    exact ENNReal.toReal_mono hfin
      (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hst) subset_rfl))
  · intro ω
    exact measure_Ioc_prod_rightContinuous (hξ.isBoundedlyFinite ω) hB hb

/-- Check of `IsPredictableOnMarks`: the product of a predictable process and of a measurable
function of the mark is predictable. -/
theorem isPredictableOnMarks_mul {v : ℝ≥0 → Ω → ℝ≥0∞}
    (hv : Measurable[𝓕.predictable] (Function.uncurry v))
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    IsPredictableOnMarks 𝓕 fun t ω s ↦ v t ω * f s := by
  unfold IsPredictableOnMarks
  exact (hv.comp measurable_fst).mul (hf.comp measurable_snd)

end Kallenberg.Internal.Compensator
