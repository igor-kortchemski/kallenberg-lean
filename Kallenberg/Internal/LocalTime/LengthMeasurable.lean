/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.Measure.Topology
public import Kallenberg.Internal.Markov.Shift
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! # Auxiliary results: Completion measurability of length

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.InverseExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe v

namespace Kallenberg.Internal.LocalTime

/-- The strict sublevel set of the excursion length from `a` is nonempty in `t > 0` exactly when
there is a visit to `a` before `b`. -/
private lemma excursionLength_lt_iff {S : Type*} [TopologicalSpace S] {a : S} (b : ℝ≥0∞) (x : CadlagPath S) :
    x.excursionLength a < b ↔ ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < b ∧ x.1 t = a := by
  rw [CadlagPath.excursionLength, gapEnd, sInf_lt_iff]
  simp only [Set.mem_image, CadlagPath.timesAt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨t, ⟨ht0, hta⟩, rfl⟩, hy⟩
    exact ⟨t, ht0, hy, hta⟩
  · rintro ⟨t, ht0, htb, hta⟩
    exact ⟨(t : ℝ≥0∞), ⟨t, ⟨ht0, hta⟩, rfl⟩, htb⟩

/-- Check for Theorems 29.13 and 29.15: the length of an excursion is measurable for the completion
of every s-finite measure on the path space. -/
theorem aemeasurable_excursionLength {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {a : S} (μ : Measure (CadlagPath S)) [SFinite μ] :
    AEMeasurable (CadlagPath.excursionLength a) μ := by
  classical
  obtain ⟨ν, hfin, hμν, -⟩ := MeasureTheory.exists_isFiniteMeasure_absolutelyContinuous μ
  have hnullν : ∀ b : ℝ≥0∞, NullMeasurableSet ((CadlagPath.excursionLength a) ⁻¹' Set.Iio b) ν := by
    intro b
    let nodeMetricSpace : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
    have hY : ∀ t : ℝ≥0, Measurable fun p : CadlagPath S × ℝ≥0 ↦ p.1.1 t :=
      fun t ↦ ((measurable_pi_apply t).comp measurable_subtype_coe).comp measurable_fst
    have hrc : ∀ p : CadlagPath S × ℝ≥0, IsRightContinuous fun t : ℝ≥0 ↦ p.1.1 t :=
      fun p ↦ p.1.2.isRightContinuous
    have heval : Measurable fun p : CadlagPath S × ℝ≥0 ↦ p.1.1 p.2 :=
      Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
        (Y := fun (t : ℝ≥0) (p : CadlagPath S × ℝ≥0) ↦ p.1.1 t) hY hrc measurable_snd
    have hA : MeasurableSet {p : CadlagPath S × ℝ≥0 | 0 < p.2 ∧ (p.2 : ℝ≥0∞) < b ∧ p.1.1 p.2 = a} := by
      have h1 : MeasurableSet {p : CadlagPath S × ℝ≥0 | 0 < p.2} :=
        measurableSet_lt measurable_const measurable_snd
      have h2 : MeasurableSet {p : CadlagPath S × ℝ≥0 | (p.2 : ℝ≥0∞) < b} :=
        measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd) measurable_const
      have h3 : MeasurableSet {p : CadlagPath S × ℝ≥0 | p.1.1 p.2 = a} :=
        heval (measurableSet_singleton a)
      exact h1.inter (h2.inter h3)
    have hset : (CadlagPath.excursionLength a) ⁻¹' Set.Iio b =
        Prod.fst '' {p : CadlagPath S × ℝ≥0 | 0 < p.2 ∧ (p.2 : ℝ≥0∞) < b ∧ p.1.1 p.2 = a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_image]
      constructor
      · intro hx
        obtain ⟨t, ht0, htb, hta⟩ := (excursionLength_lt_iff b x).1 hx
        exact ⟨(x, t), ⟨ht0, htb, hta⟩, rfl⟩
      · rintro ⟨⟨y, t⟩, ⟨ht0, htb, hty⟩, rfl⟩
        exact (excursionLength_lt_iff b y).2 ⟨t, ht0, htb, hty⟩
    rw [hset]
    exact MeasureTheory.nullMeasurableSet_fst_image_of_standardBorelSpace hA ν
  have hnullμ : ∀ b : ℝ≥0∞, NullMeasurableSet ((CadlagPath.excursionLength a) ⁻¹' Set.Iio b) μ :=
    fun b ↦ (hnullν b).mono_ac hμν
  have hmeas : NullMeasurable (CadlagPath.excursionLength a) μ :=
    measurable_of_Iio hnullμ
  exact hmeas.aemeasurable

end Kallenberg.Internal.LocalTime
