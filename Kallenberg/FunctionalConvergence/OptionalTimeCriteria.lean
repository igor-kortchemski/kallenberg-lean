/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.BlockPowers
public import Kallenberg.Internal.FunctionalConvergence.DelayAverage
public import Kallenberg.Internal.FunctionalConvergence.DelayBound
public import Kallenberg.Internal.FunctionalConvergence.ExitChain
public import Kallenberg.Internal.FunctionalConvergence.ExitControl
public import Kallenberg.Internal.FunctionalConvergence.ExponentialMean
public import Kallenberg.Internal.FunctionalConvergence.GridPhase
public import Kallenberg.Internal.FunctionalConvergence.ShortSpacings
public import Kallenberg.Internal.FunctionalConvergence.TimeChecks
public import Kallenberg.Internal.FunctionalConvergence.TimeEquivalence
public import Kallenberg.Internal.FunctionalConvergence.TimeRounding
public import Kallenberg.Internal.FunctionalConvergence.WalkBlocks
public import Kallenberg.Internal.FunctionalConvergence.WalkConvergence
public import Kallenberg.Internal.FunctionalConvergence.WalkFinite
public import Kallenberg.Internal.FunctionalConvergence.WalkVersions
public import Kallenberg.FunctionalConvergence.PathTightness

/-! # Criteria at optional times and convergence of random walks

[kallenberg2021], 23.11 to 23.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

/-! ### A5.3: properties of the Skorohod topology -/

namespace Kallenberg

/-! ### 23.11 to 23.13: the criterion of Aldous -/

/-- Both `AldousCondition` and `IsEquicontinuousAtTimes` hold for every class of random times when
all `X n` are the same càdlàg process `Z` under a common finite measure `P`, and `Z` is almost
everywhere measurable with almost surely continuous paths. A fixed jump can obstruct both
conditions. If the classes contain the constant times and `P` is nonzero and finite, then
`Z = 1_[1, ∞)` fails both conditions, as one sees from `τ n = 1 - 1/(n+1)` and `h n = 1/(n+1)`. -/
theorem aldousCondition_and_isEquicontinuousAtTimes_of_ae_continuous {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Z : Ω → CadlagMap ℝ≥0 S}
    (hZ : AEMeasurable Z P) (hZc : ∀ᵐ ω ∂P, Continuous (Z ω)) (𝓣 : ℕ → Set (Ω → ℝ≥0)) :
    AldousCondition (fun _ ↦ Z) (fun _ ↦ P) 𝓣 ∧ IsEquicontinuousAtTimes (fun _ ↦ Z) (fun _ ↦ P) 𝓣 := by
  exact Kallenberg.Internal.FunctionalConvergence.aldousCondition_and_isEquicontinuousAtTimes_of_ae_continuous hZ hZc 𝓣

section OptionalTimes

variable {Ω : ℕ → Type*} {S : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {X : ∀ n, Ω n → CadlagMap ℝ≥0 S}

/-- [kallenberg2021], Theorem 23.11 (Aldous): let `X 0, X 1, …` be càdlàg processes with values in a
separable metric space `S`. Suppose that `ρ (X n (τ n), X n (τ n + h n)) → 0` in probability, for
all times `τ n`, optional for the filtration induced by `X n`, bounded by a constant independent of
`n`, and all constants `h n > 0` with `h n → 0`. Then `limsup_n E (w̃_t (X n, h) ∧ 1) → 0` as
`h → 0`, for every `t > 0`. The condition is assumed here only for times with finitely many values,
so that the theorem contains the version for all optional times. -/
theorem tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition (hX : ∀ n, Measurable (X n))
    (hcond : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition hX hcond ht

/-- [kallenberg2021], Lemma 23.12: the condition of Theorem 23.11, on
`ρ (X n (τ n), X n (τ n + h n))` for times `τ n` bounded by one constant for all `n`, holds iff
`limsup_n sup_{σ, τ} E (ρ (X n σ, X n τ) ∧ 1) → 0` as `h → 0`, for every `t > 0`, where the supremum
extends over all optional times `σ`, `τ` with `σ ≤ τ ≤ σ + h` and `τ ≤ t`. This is the equivalence
of the second and the fifth condition of the list. Moreover, in each of the two conditions, one can
take only the optional times with finitely many values, or all weakly optional times. -/
theorem aldousCondition_tfae_isEquicontinuousAtTimes (hX : ∀ n, Measurable (X n)) :
    [AldousCondition X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      AldousCondition X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      AldousCondition X P fun n ↦ {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite},
      IsEquicontinuousAtTimes X P fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)},
      IsEquicontinuousAtTimes X P fun n ↦
        {τ | IsWeaklyOptional (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)}].TFAE := by
  exact Kallenberg.Internal.FunctionalConvergence.aldousCondition_tfae_isEquicontinuousAtTimes hX

/-- A counterexample for the reading of [kallenberg2021], Lemma 23.12, in which each stopping time
`τ n` is bounded separately. For the deterministic paths `X n = 1_[n + 1/(n+1), ∞)`, condition (14)
holds for the stopping times of the induced filtrations. With the constant stopping times `τ n = n`
and the positive increments `h n = 1/(n+1)` tending to `0`, one has
`ρ (X n (τ n), X n (τ n + h n)) = 1` for every `n`. -/
theorem exists_isEquicontinuousAtTimes_and_edist_eq_one :
    ∃ (X : ℕ → Unit → CadlagMap ℝ≥0 ℝ) (hX : ∀ n, Measurable (X n)) (τ h : ℕ → ℝ≥0),
      IsEquicontinuousAtTimes X (fun _ ↦ Measure.dirac ())
          (fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)}) ∧
        (∀ n, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun _ ↦ (τ n : WithTop ℝ≥0)) ∧
          (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧ ∀ n, edist (X n () (τ n)) (X n () (τ n + h n)) = 1 := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_isEquicontinuousAtTimes_and_edist_eq_one

end OptionalTimes

/-- For [kallenberg2021], Lemma 23.13, let `ξ k`, `k < n`, be almost everywhere measurable random
variables that are nonnegative almost surely. With no independence assumption,
`E exp (-∑ ξ k) ≤ exp (-n c) + max_k P (ξ k < c)`. It is not needed that `c > 0`, since the
inequality is immediate for `c ≤ 0`. For `n = 0` the maximum is taken to be `0`. -/
theorem integral_exp_neg_sum_le_exp_add_iSup {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {ξ : Fin n → Ω → ℝ}
    (hξ : ∀ k, AEMeasurable (ξ k) P) (hξ0 : ∀ k, 0 ≤ᵐ[P] ξ k) (c : ℝ) :
    ∫ ω, Real.exp (-∑ k, ξ k ω) ∂P ≤ Real.exp (-(n * c)) + ⨆ k, P.real {ω | ξ k ω < c} := by
  exact Kallenberg.Internal.FunctionalConvergence.integral_exp_neg_sum_le_exp_add_iSup hξ hξ0 c

/-! ### 23.14: approximation of Lévy processes by random walks -/

section RandomWalks

variable {d : ℕ} {Ω : ℕ → Type*} {Ω' : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ∀ n, ℕ → Ω n → EuclideanSpace ℝ (Fin d)}
  {r : ℕ → ℝ≥0} {X : ∀ n, Ω n → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))} {Z : Ω' → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))}

/-- For [kallenberg2021], Theorem 23.14 (Skorohod), let `Y n` be random walks in `ℝᵈ` started at `0`
and let `r n → ∞`. For each `n`, suppose the càdlàg process `X n` satisfies `X n t = Y n ⌊r n t⌋`
almost surely for all `t` together. Let `Z` be a Lévy process in `ℝᵈ` with càdlàg paths. Then
`X n 1 → Z 1` in distribution if and only if `X n → Z` in distribution for the Skorohod topology.
The numbers `r n` correspond to `m_n` in the book. It is not needed that they be integers. The
random walks and the limit may be defined on different probability spaces. The start at `0` is
needed, see
`Kallenberg.exists_isRandomWalkFrom_tendstoInDistribution_eval_one_not_tendstoInDistribution`. -/
theorem tendstoInDistribution_eval_one_iff_of_isRandomWalk (hY : ∀ n, IsRandomWalk (Y n) (P n)) (hr : Tendsto r atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = Y n ⌊r n * t⌋₊ ω) (hZ : IsLevyProcess (fun t ω ↦ Z ω t) P') :
    TendstoInDistribution (fun n ω ↦ X n ω 1) atTop (fun ω ↦ Z ω 1) P P' ↔ TendstoInDistribution X atTop Z P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_eval_one_iff_of_isRandomWalk hY hr hX hZ

/-- [kallenberg2021], Theorem 23.14, last assertion: if moreover the Lévy process `Z` is almost
surely continuous, then `X n 1 → Z 1` in distribution iff `X n → Z` in distribution for the locally
uniform topology. -/
theorem tendstoInDistribution_eval_one_iff_tendstoLocallyUniformlyInDistribution_of_isRandomWalk (hY : ∀ n, IsRandomWalk (Y n) (P n))
    (hr : Tendsto r atTop atTop) (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = Y n ⌊r n * t⌋₊ ω) (hZ : IsLevyProcess (fun t ω ↦ Z ω t) P')
    (hZc : ∀ᵐ ω ∂P', Continuous (Z ω)) :
    TendstoInDistribution (fun n ω ↦ X n ω 1) atTop (fun ω ↦ Z ω 1) P P' ↔ TendstoLocallyUniformlyInDistribution X atTop Z P P' := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_eval_one_iff_tendstoLocallyUniformlyInDistribution_of_isRandomWalk hY hr hX hZ hZc

end RandomWalks

end Kallenberg
