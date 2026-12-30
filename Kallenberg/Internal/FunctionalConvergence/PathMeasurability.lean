/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding

/-! # Measurability of random continuous paths, and the rational times

* `denseRange_nnratCast`: the rational times are dense in `ℝ≥0`.
* `measurable_continuousMap_of_eval`, `aemeasurable_continuousMap_of_eval`: a random continuous path
  is measurable, or almost everywhere measurable, if its value at each time is. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Kallenberg.Internal.FunctionalConvergence

/-- The rational times are dense in `ℝ≥0`. -/
lemma denseRange_nnratCast : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, hq, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
  lift q to ℚ≥0 using hq
  have he : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    norm_cast
  rw [he] at h1 h2
  exact ⟨_, ⟨q, rfl⟩, h1, h2⟩

/-- A map into the space of the real continuous paths is measurable for a σ-field `𝓖` on its domain
if its evaluations are. This is `ContinuousMap.measurable_iff_eval` with `𝓖` as an implicit argument
instead of an instance, for a domain that carries several σ-fields. -/
theorem measurable_continuousMap_of_eval {Ω : Type*} {𝓖 : MeasurableSpace Ω} {W : Ω → C(ℝ≥0, ℝ)}
    (h : ∀ t, Measurable fun ω ↦ W ω t) : Measurable W :=
  ContinuousMap.measurable_iff_eval.2 h

/-- A random continuous path is almost everywhere measurable if all its values are. -/
theorem aemeasurable_continuousMap_of_eval {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : Ω → C(ℝ≥0, E)}
    (h : ∀ t, AEMeasurable (fun ω ↦ X ω t) P) : AEMeasurable X P := by
  refine NullMeasurable.aemeasurable ?_
  have h1 : Measurable (fun ω : NullMeasurableSpace Ω P ↦ X ω) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (h t).nullMeasurable
  exact h1

end Kallenberg.Internal.FunctionalConvergence
