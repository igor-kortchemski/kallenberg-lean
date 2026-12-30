/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MarkovProcesses.StrongMarkovFromHomogeneity

/-! # Strong homogeneity at bounded times and the strong Markov property at finite times

Proof of `Kallenberg.forall_isStronglyHomogeneousAt_iff_forall_hasStrongMarkovAt`, in
`Kallenberg.Markov.StrongHomogeneity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MarkovProcesses

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Q : Kernel S (CadlagPath S)}

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → S} [IsMarkovKernel Q]

/-- [kallenberg2021], Theorem 11.14, strong homogeneity: let `X` be an adapted process in a
separable metric space `S`, with right-continuous paths with left limits, for a right-continuous
filtration `𝓕`, and let `Q`, `x ↦ P_x`, be a probability kernel from `S` to `D_S`. Then `X` is
strongly homogeneous at every bounded optional time iff it has the strong Markov property at every
finite optional time. The space `S` need not be complete, and nothing is assumed on the starting
points of the laws `P_x`. -/
theorem forall_isStronglyHomogeneousAt_iff_forall_hasStrongMarkovAt (hX : Adapted 𝓕 X)
    (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω) :
    (∀ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
        IsAEBoundedTime P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
        IsStronglyHomogeneousAt X (Q.map Subtype.val) τ P) ↔
      ∀ (τ : Ω → ℝ≥0) (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)),
        HasStrongMarkovAt X (Q.map Subtype.val) (fun ω ↦ (τ ω : WithTop ℝ≥0)) hτ.ambientSpace P := by
  have hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω ↦ (hcadlag ω).isRightContinuous
  constructor
  · intro hhom τ hτ
    exact hasStrongMarkovAt_of_forall_isStronglyHomogeneousAt hX hcadlag hhom hτ
  · intro hSM τ hτ _
    have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
    have hG : hτ.ambientSpace ≤ m := fun _ hA ↦ hA.1
    have hXτ : Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω :=
      measurable_eval_ambientSpace hX hrc hτ
    have hθ : Measurable[m] fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω :=
      Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous hXmeas hrc
        (measurable_of_isStoppingTime_nnreal hτ)
    exact ((hasStrongMarkovAt_iff_condIndepField_and_isStronglyHomogeneousAt hG hXτ hθ).1
      (hSM τ hτ)).2

end Kallenberg.Internal.MarkovProcesses
