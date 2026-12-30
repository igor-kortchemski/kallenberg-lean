/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
import Kallenberg.Internal.Markov.PathLaws
import Mathlib.Logic.Small.Basic

/-! # Auxiliary results: Realize path laws in arbitrary universes

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v

namespace Kallenberg.Internal.FunctionalConvergence.PathLawTransport

/-- Any probability measure on a measurable space carrying an injective real-valued observable is
the image of a probability measure on a measurable space in an arbitrary universe. -/
theorem exists_measure_map_eq_of_injective {D : Type u} [MeasurableSpace D] (code : D → ℝ) (hi : Function.Injective code)
    (μ : Measure D) [IsProbabilityMeasure μ] :
    ∃ (W : Type v) (_ : MeasurableSpace W) (p : Measure W) (Y : W → D),
      IsProbabilityMeasure p ∧ Measurable Y ∧ p.map Y = μ := by
  have : Small.{v} (ULift.{v} ℝ) := inferInstance
  have : Small.{v} D := small_of_injective (f := fun d ↦ ULift.up (code d))
    (fun a b h ↦ hi (ULift.up_inj.mp h))
  let W := Shrink.{v} D
  let e : D ≃ W := equivShrink D
  let Y : W → D := e.symm
  let mW : MeasurableSpace W := MeasurableSpace.comap Y inferInstance
  let p : @Measure W mW := @Measure.map D W inferInstance mW e μ
  have hY : Measurable[mW] Y := comap_measurable Y
  have he : Measurable[inferInstance, mW] e := by
    rw [measurable_comap_iff]
    have h : (Y ∘ e : D → D) = id := by
      ext x
      simp [Y, e]
    rw [h]
    exact measurable_id
  refine ⟨W, mW, p, Y, inferInstance, hY, ?_⟩
  rw [Measure.map_map (g := Y) (f := e) hY he]
  have h : (Y ∘ e : D → D) = id := by
    ext x
    simp [Y, e]
  rw [h, Measure.map_id]

/-- Transition kernels of a process are preserved when the underlying probability space is mapped
onto another one carrying the process law. -/
theorem exists_hasTransitionKernels_comp_of_map_eq {I E W D : Type*} [LinearOrder I] [MeasurableSpace E]
    {m : MeasurableSpace W} {d : MeasurableSpace D} {p : Measure W} [IsProbabilityMeasure p]
    {q : Measure D} [IsProbabilityMeasure q] {Y : W → D} (hm : Measurable Y) (he : p.map Y = q)
    {X : I → D → E} {F : Filtration I d} {K : I → I → Kernel E E}
    (h : HasTransitionKernels X F K q) :
    ∃ G : Filtration I m, HasTransitionKernels (fun t ↦ X t ∘ Y) G K p := by
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (h.adapted t).mono (F.le t) le_rfl
  let X' : I → W → E := fun t ↦ X t ∘ Y
  have hX'm : ∀ t, Measurable (X' t) := fun t ↦ (hXm t).comp hm
  have hcoord : HasTransitionKernels (fun t (x : I → E) ↦ x t) Filtration.piLE K
      (q.map fun x t ↦ X t x) := Kallenberg.Internal.Markov.hasTransitionKernels_eval_map h
  have hg : Measurable fun x : D ↦ fun t : I ↦ X t x := Measurable.of_eval hXm
  have hlaw : p.map (fun w t ↦ X' t w) = q.map (fun x t ↦ X t x) := by
    have hcomp : (fun w t ↦ X' t w) = (fun x t ↦ X t x) ∘ Y := rfl
    rw [hcomp, ← Measure.map_map hg hm, he]
  refine ⟨Filtration.induced X' hX'm, ?_⟩
  refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map hX'm ?_
  rw [hlaw]
  exact hcoord

end Kallenberg.Internal.FunctionalConvergence.PathLawTransport
