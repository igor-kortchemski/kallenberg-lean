/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.StrongHomogeneityDefinitions
public import Kallenberg.Internal.MarkovProcesses.StrongMarkovFromHomogeneity
public import Kallenberg.Internal.MarkovProcesses.StrongMarkovEquivalence

/-! # Strong homogeneity and the strong Markov property

[kallenberg2021], 11.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 11.15: absorption -/

section Absorption

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Q : Kernel S (CadlagPath S)}

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → S} [IsMarkovKernel Q]

/-! ### 11.14: strong homogeneity and the strong Markov property -/

/-- [kallenberg2021], Theorem 11.14, strong homogeneity: let `X` be an adapted process in a
separable metric space `S`, with right-continuous paths with left limits, for a right-continuous
filtration `𝓕`, and let `Q`, `x ↦ P_x`, be a probability kernel from `S` to `D_S`. Then `X` is
strongly homogeneous at every bounded optional time iff it has the strong Markov property at every
finite optional time. The space `S` need not be complete, and nothing is assumed on the starting
points of the laws `P_x`. -/
theorem forall_isStronglyHomogeneousAt_iff_forall_hasStrongMarkovAt (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω) :
    (∀ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) → IsAEBoundedTime P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
        IsStronglyHomogeneousAt X (Q.map Subtype.val) τ P) ↔
      ∀ (τ : Ω → ℝ≥0) (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)),
        HasStrongMarkovAt X (Q.map Subtype.val) (fun ω ↦ (τ ω : WithTop ℝ≥0)) hτ.ambientSpace P := by
  exact Kallenberg.Internal.MarkovProcesses.forall_isStronglyHomogeneousAt_iff_forall_hasStrongMarkovAt hX hcadlag

/-- [kallenberg2021], Theorem 11.14, the implication from (i) to (ii) for optional times which may
be infinite: if `X` is strongly homogeneous at every bounded optional time, then
`P(θ_τ X ∈ B | 𝓕_τ) = P_{X_τ}(B)` a.s. on `{τ < ∞}`, for every optional time `τ`. The book states it
for `τ < ∞`. -/
theorem hasStrongMarkovAt_of_forall_isStronglyHomogeneousAt (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) → IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    HasStrongMarkovAt X (Q.map Subtype.val) τ hτ.ambientSpace P := by
  exact Kallenberg.Internal.MarkovProcesses.hasStrongMarkovAt_of_forall_isStronglyHomogeneousAt hX hcadlag hhom hτ

end Absorption

end Kallenberg

