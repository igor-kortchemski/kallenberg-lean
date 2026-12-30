/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.AsymptoticInvariantSampling
public import Kallenberg.Internal.ErgodicTheory.InvariantSamplingFlows
public import Kallenberg.Internal.ErgodicTheory.ExactInvariantSamplingCounterexample

/-! # Asymptotically invariant sampling from stationary processes

[kallenberg2021], 27.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg

/-! ### Asymptotically invariant sampling, 27.1 -/

section Sampling

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P' n)] {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]

/-- [kallenberg2021], Lemma 27.1, for `T = ℝ`: let `X` be a stationary, jointly measurable process
on `ℝ` in a Polish space `S`, let `ξ_n` be a `μ_n`-sample from `X`, where the laws `μ_n` on `ℝ^∞`
are asymptotically invariant, and let `η` be the conditional law of `X_0` given `𝓘_X`. Then
`ξ_n → ζ` in distribution in `S^∞`, where `ζ` has the law `E η^∞`. Here `𝓘_X` is given by the sets
of paths that are invariant up to null events, `processInvariants`. With exactly invariant sets of
paths the statement can fail, see `exists_isStationaryProcess_not_tendstoInLaw_sampleLaw`. The
samples can be defined on any probability spaces. A version `η` with the two properties exists, see
`exists_version_hasConditionalLaw`. -/
theorem tendstoInDistribution_sample_real {X : ℝ → Ω → S} (hX : Measurable fun q : ℝ × Ω ↦ X q.1 q.2) (hst : IsStationaryProcess X P)
    {μ : ℕ → Measure (ℕ → ℝ)} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariantOnSequences μ atTop)
    {ξ : ∀ n, ℕ → Ω' n → S} (hξ : ∀ n, HasLaw (fun ω i ↦ ξ n i ω) (sampleLaw X P (μ n)) (P' n)) {η : Ω → Measure S} (hη : Measurable η)
    (hη' : HasConditionalLaw (processInvariants X P) (X 0) η P) {ζ : ℕ → Ω₀ → S}
    (hζ : HasLaw (fun ω i ↦ ζ i ω) (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P₀) :
    TendstoInDistribution (fun n ω i ↦ ξ n i ω) atTop (fun ω i ↦ ζ i ω) P' P₀ := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInDistribution_sample_real hX hst hμ hξ hη hη' hζ

/-- [kallenberg2021], Lemma 27.1, for `T = ℤ`: the same statement for a stationary sequence indexed
by `ℤ`, where `𝓘_X` is given by the exactly invariant sets of sequences. -/
theorem tendstoInDistribution_sample_int {X : ℤ → Ω → S} (hX : ∀ k, Measurable (X k)) (hst : IsStationaryProcess X P)
    {μ : ℕ → Measure (ℕ → ℤ)} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariantOnSequences μ atTop)
    {ξ : ∀ n, ℕ → Ω' n → S} (hξ : ∀ n, HasLaw (fun ω i ↦ ξ n i ω) (sampleLaw X P (μ n)) (P' n)) {η : Ω → Measure S} (hη : Measurable η)
    (hη' : HasConditionalLaw ((MeasurableSpace.jointInvariants fun k : ℤ ↦ shiftPath (S := S) k).comap fun ω k ↦ X k ω) (X 0) η P)
    {ζ : ℕ → Ω₀ → S} (hζ : HasLaw (fun ω i ↦ ζ i ω) (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P₀) :
    TendstoInDistribution (fun n ω i ↦ ξ n i ω) atTop (fun ω i ↦ ζ i ω) P' P₀ := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInDistribution_sample_int hX hst hμ hξ hη hη' hζ

/-- [kallenberg2021], Lemma 27.1, for `T = ℝ` and a process `X_s = f(T_s χ)`, where the measurable
flow `(T_s)`, `s ∈ ℝ`, preserves the law of `χ`: here `η` is the conditional law of `f(χ)` given the
exactly invariant σ-field of the flow. This applies to processes with paths in a set where the
shifts are jointly measurable, see `isMeasurableFlow_shift`. -/
theorem tendstoInDistribution_sample_flow {V : Type*} [MeasurableSpace V] {χ : Ω → V} (hχ : Measurable χ) {T : ℝ → V → V}
    (hT : IsMeasurableFlow T) (hTχ : ∀ s, MeasurePreserving (T s) (P.map χ) (P.map χ)) {f : V → S} (hf : Measurable f)
    {μ : ℕ → Measure (ℕ → ℝ)} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariantOnSequences μ atTop)
    {ξ : ∀ n, ℕ → Ω' n → S} (hξ : ∀ n, HasLaw (fun ω i ↦ ξ n i ω) (sampleLaw (fun s ω ↦ f (T s (χ ω))) P (μ n)) (P' n))
    {η : Ω → Measure S} (hη : Measurable η)
    (hη' : HasConditionalLaw ((MeasurableSpace.jointInvariants T).comap χ) (fun ω ↦ f (χ ω)) η P) {ζ : ℕ → Ω₀ → S}
    (hζ : HasLaw (fun ω i ↦ ζ i ω) (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P₀) :
    TendstoInDistribution (fun n ω i ↦ ξ n i ω) atTop (fun ω i ↦ ζ i ω) P' P₀ := by
  exact Kallenberg.Internal.ErgodicTheory.tendstoInDistribution_sample_flow hχ hT hTχ hf hμ hξ hη hη' hζ

/-- [kallenberg2021], Lemma 27.1, for `T = ℝ`, does not hold if `𝓘_X` is given by the exactly
invariant sets in the space of all paths. Let `X_s = ζ` for all `s`, where `ζ` is `0` or `1` with
probability `1/2`. Every sample is `(ζ, ζ, …)`. The exactly invariant σ-field is trivial, so that
`η` is the law of `ζ` and `E η^∞` is the law of independent copies of `ζ`. The last condition says
that the laws of the samples do not converge weakly to `E η^∞`. -/
theorem exists_isStationaryProcess_not_tendstoInLaw_sampleLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ) (μ : ℕ → Measure (ℕ → ℝ)) (η : Ω → Measure ℝ), IsProbabilityMeasure P ∧
      (Measurable fun q : ℝ × Ω ↦ X q.1 q.2) ∧ IsStationaryProcess X P ∧ (∀ n, IsProbabilityMeasure (μ n)) ∧
        Measure.IsAsymptoticallyInvariantOnSequences μ atTop ∧ Measurable η ∧
          HasConditionalLaw ((MeasurableSpace.jointInvariants fun s : ℝ ↦ shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω) (X 0) η P ∧
            ¬ TendstoInLaw (fun (_ : ℕ) (x : ℕ → ℝ) ↦ x) atTop (fun x : ℕ → ℝ ↦ x) (fun n ↦ sampleLaw X P (μ n))
              (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isStationaryProcess_not_tendstoInLaw_sampleLaw

end Sampling

end Kallenberg

