/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.Measure.InvariantDisintegration
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Palm kernels of a random point

A Markov kernel is jointly σ-finite, so it satisfies the σ-finiteness condition in the definition of
a Palm kernel. For a random point `τ`, the Campbell measure of `(δ_τ, η)` is the joint law of
`(τ, η)`. If `η` is a function of `τ`, the Palm kernel of `η` is therefore deterministic. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- A Markov kernel is jointly σ-finite. -/
theorem isJointlySigmaFinite_of_isMarkovKernel (κ : Kernel S T) [IsMarkovKernel κ] : Kernel.IsJointlySigmaFinite κ := by
  refine ⟨fun _ ↦ 1, measurable_const, fun _ ↦ zero_lt_one, fun s ↦ ?_⟩
  simp

/-- The Campbell measure of the unit mass at a random point `τ`, with the mark `η`, is the joint law
of `(τ, η)`. -/
theorem campbellMeasure_dirac {Ω : Type*} [MeasurableSpace Ω] {τ : Ω → S} {η : Ω → T} (hτ : Measurable τ) (hη : Measurable η) (P : Measure Ω) :
    campbellMeasure (fun ω ↦ Measure.dirac (τ ω)) η P = P.map fun ω ↦ (τ ω, η ω) := by
  have h : (fun ω ↦ (Measure.dirac (τ ω)).map fun s ↦ (s, η ω)) = fun ω ↦ Measure.dirac (τ ω, η ω) :=
    funext fun ω ↦ Measure.map_dirac' (measurable_id.prodMk measurable_const) (τ ω)
  rw [campbellMeasure, h]
  exact Measure.bind_dirac_eq_map P (hτ.prodMk hη)

/-- If `U` has the law `P`, then a Palm kernel of `f(U)` with respect to `δ_U`, for the measure `P`,
is the unit mass at `f(s)`, for almost every `s`. -/
theorem ae_eq_dirac_of_isPalmKernel_dirac [StandardBorelSpace T] {f : S → T} (hf : Measurable f) {P : Measure S} {κ : Kernel S T}
    (hκ : IsPalmKernel κ P (fun ω : S ↦ Measure.dirac ω) f P) : ∀ᵐ s ∂P, κ s = Measure.dirac (f s) := by
  have : SigmaFinite P := hκ.sigmaFinite
  have : IsSFiniteKernel κ := hκ.isSFiniteKernel
  have h : P ⊗ₘ κ = P ⊗ₘ Kernel.deterministic f hf := by
    rw [← hκ.campbellMeasure_eq, Measure.compProd_deterministic hf]
    exact campbellMeasure_dirac measurable_id hf P
  filter_upwards [Internal.Measure.ae_eq_of_compProd_eq_of_isSFiniteKernel h] with s hs
  rw [hs, Kernel.deterministic_apply]

end Kallenberg.Internal.PalmMeasures
