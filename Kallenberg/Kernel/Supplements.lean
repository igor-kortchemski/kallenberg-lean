/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.WithDensity
public import Kallenberg.Internal.Measure.KernelSupplements

/-! # Supplements on kernels and Hilbert bases

[kallenberg2021], 3.2 (i) and (ii), A3.7 (ii). -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg

universe u v w

/-- [kallenberg2021], Lemma 3.2 (i). Integration against an s-finite kernel preserves joint
measurability for nonnegative extended-real-valued functions, and the fiberwise density again
defines an s-finite kernel. -/
theorem _root_.ProbabilityTheory.Kernel.measurable_lintegral_and_isSFiniteKernel_withDensity {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Kernel S T) [IsSFiniteKernel μ] (f : S × T → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun s ↦ ∫⁻ t, f (s, t) ∂(μ s)) ∧
      IsSFiniteKernel (μ.withDensity fun s t ↦ f (s, t)) := by
  exact ⟨hf.lintegral_kernel_prod_right',
    Kernel.isSFiniteKernel_withDensity_of_measurable μ (f := fun s t ↦ f (s, t)) hf⟩

/-- [kallenberg2021], Lemma 3.2 (ii). The map of an s-finite kernel by the fibers of a jointly
measurable map is again an s-finite kernel. -/
theorem _root_.ProbabilityTheory.Kernel.exists_isSFiniteKernel_apply_eq_map {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSpace U] (μ : Kernel S T) [IsSFiniteKernel μ]
    (f : S × T → U) (hf : Measurable f) :
    ∃ ν : Kernel S U, IsSFiniteKernel ν ∧
      ∀ s, ν s = (μ s).map (fun t ↦ f (s, t)) := by
  exact Kernel.exists_isSFiniteKernel_map_section μ hf

/-- [kallenberg2021], Lemma A3.7 (ii). Any two orthonormal bases of a real Hilbert space have
the same cardinality. -/
theorem hilbertBasis_cardinal_mk_eq {H : Type w} {ι : Type u} {ι' : Type v}
    [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) (b' : HilbertBasis ι' ℝ H) :
    Cardinal.lift.{v, u} (Cardinal.mk ι) = Cardinal.lift.{u, v} (Cardinal.mk ι') := by
  exact le_antisymm (HilbertBasis.lift_cardinal_mk_le b' b) (HilbertBasis.lift_cardinal_mk_le b b')

end Kallenberg
