/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals

/-! # Masses of moving sets, and point measures of mass one

Shared lemmas of the proofs of Chapter 31:

* the mass of a set that depends measurably on a parameter, as a ball or a point, is a measurable
  function of the measure and of the parameter; the measure is replaced by its boundedly finite
  version, see `evalKernelVersion`;
* a point measure of mass `1` on a bounded set is a Dirac mass there. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

section Evaluation

variable {S : Type*} [MeasurableSpace S]

/-- The mass of the section `{y | (a, y) ∈ s}` of a measurable set `s` is a measurable function of
the measure and of `a`. -/
theorem measurable_evalKernelVersion_prodMk_left [Bornology S] [LocalizedSpace S] {α : Type*} [MeasurableSpace α] {s : Set (α × S)}
    (hs : MeasurableSet s) :
    Measurable fun p : Measure S × α ↦ evalKernelVersion (S := S) p.1 (Prod.mk p.2 ⁻¹' s) := by
  have hE : IsSFiniteKernel (evalKernelVersion (S := S)) := isSFiniteKernel_evalKernelVersion
  let K : Kernel (Measure S × α) S := (evalKernelVersion (S := S)).comap Prod.fst measurable_fst
  have hK : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap (κ := evalKernelVersion (S := S)) measurable_fst
  have hs' : MeasurableSet {q : (Measure S × α) × S | (q.1.2, q.2) ∈ s} := (measurable_fst.snd.prodMk measurable_snd) hs
  exact Kernel.measurable_kernel_prodMk_left (κ := K) hs'

/-- The mass of the ball `B(c, r)` is a measurable function of the measure, of `c` and of `r`. -/
theorem measurable_evalKernelVersion_ball [PseudoMetricSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [LocalizedSpace S] :
    Measurable fun p : Measure S × (S × ℝ) ↦ evalKernelVersion (S := S) p.1 (Metric.ball p.2.1 p.2.2) :=
  measurable_evalKernelVersion_prodMk_left (s := {q : (S × ℝ) × S | dist q.2 q.1.1 < q.1.2})
    (measurableSet_lt (measurable_snd.dist measurable_fst.fst) measurable_fst.snd)

/-- The mass of the point `x` is a measurable function of the measure and of `x`. -/
theorem measurable_evalKernelVersion_singleton [MetricSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [LocalizedSpace S] :
    Measurable fun p : Measure S × S ↦ evalKernelVersion (S := S) p.1 {p.2} :=
  measurable_evalKernelVersion_prodMk_left (s := {q : S × S | q.2 = q.1}) (isClosed_eq continuous_snd continuous_fst).measurableSet

end Evaluation

/-- A point measure with mass `1` on a bounded measurable set `B` is a Dirac mass on `B`. -/
theorem exists_restrict_eq_dirac_of_isPointMeasure {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    {μ : Measure S} (hμ : μ.IsPointMeasure) {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hμB : μ B = 1) :
    ∃ x : S, μ.restrict B = Measure.dirac x := by
  have h1 : (μ.restrict B) Set.univ = 1 := by rw [Measure.restrict_apply_univ, hμB]
  have : NeZero (μ.restrict B) := ⟨fun h ↦ by simp [h] at h1⟩
  have : IsZeroOneMeasure (μ.restrict B) := by
    refine ⟨fun A hA ↦ ?_⟩
    rw [Measure.restrict_apply hA]
    obtain ⟨n, hn⟩ := hμ (A ∩ B) (hA.inter hB) (hBb.subset Set.inter_subset_right)
    have hle : (n : ℝ≥0∞) ≤ 1 := by
      rw [← hn, ← hμB]
      exact measure_mono Set.inter_subset_right
    have hn1 : n ≤ 1 := by exact_mod_cast hle
    rw [hn]
    interval_cases n <;> simp
  exact IsZeroOneMeasure.exists_eq_dirac

end Kallenberg.Internal.PalmMeasures
