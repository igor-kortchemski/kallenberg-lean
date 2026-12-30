/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.Definitions
public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.DistanceExits
public import Kallenberg.Internal.FunctionalConvergence.ModulusMeasurable

/-! # Tightness at optional times in a metric space that need not be separable

[kallenberg2021], 23.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Kallenberg

/-- [kallenberg2021], formula (11) of Chapter 23: the expectation in this formula is that of a
random variable, in a metric space that need not be separable. If `X` is a random càdlàg path such
that `ρ (X s, X t)` is a random variable for all deterministic times `s` and `t`, then the modified
modulus `w̃_t (X, h)` is a random variable, for all `t` and `h`. No σ-field on `S` is needed. If the
distance of `S` is jointly measurable, one can take for `X` the identity map of the path space: the
modified modulus is measurable for the σ-field of the evaluations. -/
theorem measurable_modifiedModulus_of_measurable_edist {Ω S : Type*} {m : MeasurableSpace Ω} [PseudoEMetricSpace S] {X : Ω → CadlagMap ℝ≥0 S}
    (hd : ∀ s t : ℝ≥0, Measurable fun ω ↦ edist (X ω s) (X ω t)) (t : ℝ≥0) (h : ℝ) :
    Measurable fun ω ↦ modifiedModulus (X ω) t h := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_modifiedModulus_of_measurable_edist hd t h

/-- For [kallenberg2021], Theorem 23.11 (Aldous), let `X n` be measurable random càdlàg paths on
possibly different probability spaces with values in a pseudo-emetric space `S` whose extended
distance `ρ` is measurable for the product σ-field on `S × S`. Suppose that
`ρ (X n (τ n), X n (τ n + h n)) → 0` in probability for every sequence of finitely valued stopping
times `τ n` for the filtrations induced by `X n`, bounded pointwise by a common constant, and every
sequence of positive constants `h n → 0`. Then `limsup_n E (w̃_t (X n, h) ∧ 1) → 0` as `h ↓ 0` for
every `t ≥ 0`, with `E` denoting the lower integral under `P n`. At `t = 0` the modulus is zero. It
is enough to test finitely valued stopping times. The modulus is measurable by
`measurable_modifiedModulus_of_measurable_edist`. No further relation between the σ-field and the
topology of `S` is needed. A separable metric space with its Borel σ-field has jointly measurable
distance, as used in `tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition`. -/
theorem tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist {Ω : ℕ → Type*} {S : Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [PseudoEMetricSpace S] [MeasurableSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hX : ∀ n, Measurable (X n)) (hd : Measurable fun p : S × S ↦ edist p.1 p.2)
    (hcond : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})
    (t : ℝ≥0) :
    Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist hX hd hcond t

/-- [kallenberg2021], Theorem 23.11 (Aldous), with a hypothesis on the processes instead of the
space: the conclusion of
`tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist` holds as soon as,
for all `n` and all deterministic times `s ≤ t`, the distance `ρ (X n s, X n t)` is measurable for
the σ-field at time `t` of the filtration induced by `X n`. This always holds if the distance of `S`
is jointly measurable. It also holds, in any metric space with its Borel σ-field, if all the values
of each process lie in a separable set. The hypothesis is stronger than that of
`aldousCondition_tfae_isEquicontinuousAtTimes_of_measurable_edist`, where the distances are only
random variables on the sample space: here the infima of the successive sets of times at which the
distance exceeds `ε` must be weakly optional. -/
theorem tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist_inducedFiltration {Ω : ℕ → Type*} {S : Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] [PseudoEMetricSpace S] [MeasurableSpace S]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} (hX : ∀ n, Measurable (X n))
    (hd : ∀ n (s t : ℝ≥0), s ≤ t → Measurable[CadlagMap.inducedFiltration (X n) (hX n) t] fun ω ↦ edist (X n ω s) (X n ω t))
    (hcond : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite})
    (t : ℝ≥0) :
    Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition_of_measurable_edist_inducedFiltration hX hd hcond t

/-- What the joint measurability of the distance means for the processes: it holds if and only if
the distance between the values of a càdlàg path at two given distinct times `s < t` is measurable
for the σ-field of the evaluations on the path space. So the distance `ρ (X s, X t)` is a random
variable for every measurable process `X` exactly when the distance is jointly measurable. -/
theorem measurable_edist_iff_measurable_edist_eval {S : Type*} [PseudoEMetricSpace S] [MeasurableSpace S] {s t : ℝ≥0} (hst : s < t) :
    Measurable (fun p : S × S ↦ edist p.1 p.2) ↔ Measurable fun x : CadlagMap ℝ≥0 S ↦ edist (x s) (x t) := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_edist_iff_measurable_edist_eval hst

end Kallenberg
