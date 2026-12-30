/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.JointDistance

/-! # Conditions at optional times in a metric space that need not be separable

[kallenberg2021], 23.12. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Kallenberg

/-- [kallenberg2021], Lemma 23.12, in a metric space that need not be separable: let `X 0, X 1, …`
be càdlàg processes such that `ρ (X n s, X n t)` is a random variable for all `n`, `s`, `t`. Then
the condition of Theorem 23.11, on `ρ (X n (τ n), X n (τ n + h n))`, holds iff
`limsup_n sup_{σ, τ} E (ρ (X n σ, X n τ) ∧ 1) → 0` as `h → 0`, for every `t > 0`, where the supremum
extends over all optional times `σ`, `τ` with `σ ≤ τ ≤ σ + h` and `τ ≤ t`. This is the equivalence
of the second and the fifth condition of the list. Moreover, in each of the two conditions, one can
take only the optional times with finitely many values, or all weakly optional times. As in
`aldousCondition_tfae_isEquicontinuousAtTimes`, the times `τ n` are bounded by a constant
independent of `n`. If `S` is a separable metric space with its Borel σ-field, the hypothesis on the
distances always holds. No relation between the σ-field and the topology of `S` is needed. -/
theorem aldousCondition_tfae_isEquicontinuousAtTimes_of_measurable_edist {Ω : ℕ → Type*} {S : Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [PseudoEMetricSpace S] [MeasurableSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hX : ∀ n, Measurable (X n))
    (hd : ∀ n (s t : ℝ≥0), Measurable fun ω ↦ edist (X n ω s) (X n ω t)) :
    [AldousCondition X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      AldousCondition X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      AldousCondition X P fun n ↦ {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      IsEquicontinuousAtTimes X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)}].TFAE := by
  exact Kallenberg.Internal.FunctionalConvergence.aldousCondition_tfae_isEquicontinuousAtTimes_of_measurable_edist hX hd

end Kallenberg
