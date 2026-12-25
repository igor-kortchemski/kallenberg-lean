/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-! # Kernels

[kallenberg2021], 3.1 and 3.4.

Statements that follow from Mathlib by a short argument. -/

public section

open scoped ENNReal
open MeasureTheory
open ProbabilityTheory

namespace Kallenberg

/-- [kallenberg2021], Lemma 3.1(v). A kernel is read as a measurable map into `Measure β`
(the book's (ii)); the Dirac map `s ↦ δ_{f s}` is measurable exactly when `f` is, for
arbitrary measurable spaces. -/
theorem measurable_dirac_comp_iff {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (f : α → β) :
    Measurable (fun a ↦ Measure.dirac (f a)) ↔ Measurable f := by
  constructor
  · intro h s hs
    have heq : f ⁻¹' s = (fun a ↦ (Measure.dirac (f a)) s) ⁻¹' {1} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Measure.dirac_apply' _ hs]
      exact (Set.indicator_eq_one_iff_mem ENNReal).symm
    rw [heq]
    exact ((Measure.measurable_coe hs).comp h) (measurableSet_singleton 1)
  · exact fun hf ↦ Measure.measurable_dirac.comp hf

/-- [kallenberg2021], Lemma 3.1(vi). Measurability of the identity kernel is
expressed directly as measurability of the identity on the Giry space of measures. -/
theorem measurable_id_measure (α : Type*) [MeasurableSpace α] :
    Measurable (id : Measure α → Measure α) := measurable_id

/-- [kallenberg2021], Theorem 3.4(iii), finite-measure case.  The target is
standard Borel and nonempty; Mathlib returns a Markov disintegration of the first marginal. -/
theorem disintegration_finite {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] (ρ : Measure (S × T)) [IsFiniteMeasure ρ] :
    ∃ μ : Kernel S T, IsMarkovKernel μ ∧ ρ.fst ⊗ₘ μ = ρ := by
  exact ⟨ρ.condKernel, inferInstance, Measure.disintegrate ρ ρ.condKernel⟩

end Kallenberg
