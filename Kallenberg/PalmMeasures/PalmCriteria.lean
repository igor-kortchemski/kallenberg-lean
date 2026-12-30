/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.MeckeCriterion
public import Kallenberg.Internal.PalmMeasures.PoissonPalmCriterion
public import Kallenberg.Internal.PalmMeasures.MixedPoissonPalmMeasures
public import Kallenberg.Internal.PalmMeasures.MixedBinomialPalmMeasures
public import Kallenberg.Internal.PalmMeasures.ConditionalCampbellKernels
public import Kallenberg.Internal.PalmMeasures.ConditionalPalmCommutation
public import Kallenberg.Internal.PalmMeasures.ConditionalIntensityPalmDuality

/-! # Palm criteria for Poisson processes and conditional intensities

[kallenberg2021], 31.10 to 31.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Mixed Poisson and binomial processes, Poisson criterion, 31.10 and 31.11 -/

section Mixed

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {ξ : Ω → Measure S} {lam : Measure S}

/-- [kallenberg2021], Theorem 31.10 (i), for a mixed Poisson process `ξ` based on `λ`, with mixing
variable `α`: there are Palm kernels of `ξ` for the measure `λ`, and for each of them the law of
`ξ - δ_s` under the Palm measure at `s` is `M(λ, -φ')`, for almost every `s`. If `φ` is the Laplace
transform of the law of `α`, then `-φ'` is the one of the measure `a P{α ∈ da}`. This measure can be
infinite. -/
theorem exists_isPalmKernel_and_map_sub_dirac_eq_mixedPoissonLaw [StandardBorelSpace S] {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) :
    (∃ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) ∧
      ∀ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P →
        ∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) =
          mixedPoissonLaw lam ((P.map α).withDensity fun a ↦ (a : ℝ≥0∞)) := by
  exact Kallenberg.Internal.PalmMeasures.exists_isPalmKernel_and_map_sub_dirac_eq_mixedPoissonLaw hξ

/-- [kallenberg2021], Theorem 31.10 (i), for a mixed binomial process `ξ` based on `λ / ‖λ‖`, with
`0 < ‖λ‖ < ∞`, and with number of points `N`. If `φ(t) = E(1 - t / ‖λ‖)^N`, then `-φ'` corresponds
to the measure with mass `n P{N = n} / ‖λ‖` at `n - 1`. -/
theorem exists_isPalmKernel_and_map_sub_dirac_eq_mixedBinomialLaw [StandardBorelSpace S] [IsFiniteMeasure lam] (hlam : lam ≠ 0)
    {N : Ω → ℕ} (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P) :
    (∃ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) ∧
      ∀ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P →
        ∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) =
          mixedBinomialLaw ((lam Set.univ)⁻¹ • lam)
            (((P.map N).withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1) := by
  exact Kallenberg.Internal.PalmMeasures.exists_isPalmKernel_and_map_sub_dirac_eq_mixedBinomialLaw hlam hξ

/-- [kallenberg2021], Theorem 31.10 (ii), for a mixed Poisson process: the law of `ξ - δ_s` under
the Palm measure at `s` is the law of `ξ`, for almost every `s`, iff `ξ` is a Poisson process with
intensity `λ`. -/
theorem ae_map_sub_dirac_eq_map_iff_isPoissonProcess_of_isMixedPoissonProcess [StandardBorelSpace S] {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ lam α P) {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hκ : IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    (∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) = P.map ξ) ↔ IsPoissonProcess ξ lam P := by
  exact Kallenberg.Internal.PalmMeasures.ae_map_sub_dirac_eq_map_iff_isPoissonProcess_of_isMixedPoissonProcess hξ hκ

/-- [kallenberg2021], Theorem 31.10 (ii), for a mixed binomial process: the law of `ξ - δ_s` under
the Palm measure at `s` is the law of `ξ`, for almost every `s`, iff `ξ` is a Poisson process with
intensity `λ`. -/
theorem ae_map_sub_dirac_eq_map_iff_isPoissonProcess_of_isMixedBinomialProcess [StandardBorelSpace S] [IsFiniteMeasure lam] (hlam : lam ≠ 0)
    {N : Ω → ℕ} (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P) {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hκ : IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    (∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) = P.map ξ) ↔ IsPoissonProcess ξ lam P := by
  exact Kallenberg.Internal.PalmMeasures.ae_map_sub_dirac_eq_map_iff_isPoissonProcess_of_isMixedBinomialProcess hlam hξ hκ

/-- [kallenberg2021], Corollary 31.11: a random measure `ξ` with σ-finite intensity is a Poisson
process iff, for almost every `s` for `E ξ`, the law of `ξ` under the Palm measure at `s` is the law
of `ξ + δ_s`. -/
theorem isPoissonProcess_iff_ae_palmKernel_eq_map_add_dirac [StandardBorelSpace S] (hξ : IsRandomMeasure ξ P) [SigmaFinite (P.bind ξ)]
    {κ : Kernel S (BoundedlyFiniteMeasure S)} (hκ : IsPalmKernel κ (P.bind ξ) ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    IsPoissonProcess ξ (P.bind ξ) P ↔
      ∀ᵐ s ∂(P.bind ξ), ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S)) = P.map fun ω ↦ ξ ω + Measure.dirac s := by
  exact Kallenberg.Internal.PalmMeasures.isPoissonProcess_iff_ae_palmKernel_eq_map_add_dirac hξ hκ

/-- [kallenberg2021], after Corollary 31.11, the Mecke equation: a random measure `ξ` with σ-finite
intensity is a Poisson process iff `E ∫ f(s, ξ) ξ(ds) = ∫ E f(s, ξ + δ_s) E ξ(ds)` for every
measurable `f ≥ 0`. -/
theorem isPoissonProcess_iff_mecke (hξ : IsRandomMeasure ξ P) [SigmaFinite (P.bind ξ)] :
    IsPoissonProcess ξ (P.bind ξ) P ↔ ∀ f : S × Measure S → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P = ∫⁻ s, ∫⁻ ω, f (s, ξ ω + Measure.dirac s) ∂P ∂(P.bind ξ) := by
  exact Kallenberg.Internal.PalmMeasures.isPoissonProcess_iff_mecke hξ

end Mixed

/-! ### Iteration and duality, 31.12 and 31.13 -/

section Iteration

variable {Ω S T U : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
  [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace U] [StandardBorelSpace U] {ξ : Ω → Measure S}
  {η : Ω → T} {ζ : Ω → U}

/-- [kallenberg2021], Theorem 31.12 (i): if `C_{ξ,η}` is σ-finite, then the conditional intensity of
`ξ` given `η`, computed with a conditional law `μ'` of `(ξ, ζ)` given `η`, is almost surely
σ-finite. -/
theorem ae_sigmaFinite_bind_condDistrib (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)] {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P) :
    ∀ᵐ ω ∂P, SigmaFinite ((μ' (η ω)).bind fun z ↦ (z.1 : Measure S)) := by
  exact Kallenberg.Internal.PalmMeasures.ae_sigmaFinite_bind_condDistrib hξ hη hζ hμ'

/-- [kallenberg2021], before Theorem 31.12: the kernels of this theorem exist, for each supporting
measure `ν`: a Palm kernel `κ` of `(η, ζ)`; the conditional laws `α (s, t)` of `ζ` given `η = t`
under `κ s`; a conditional law `μ'` of `(ξ, ζ)` given `η`; and probability kernels `β (t, ·)` that
are Palm kernels of the second variable with respect to the first one, under `μ' t`. -/
theorem exists_iterated_palmKernels (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)] {ν : Measure S} (hν : IsSupportingMeasure ν ξ P) :
    ∃ (κ : Kernel S (T × U)) (α : Kernel (S × T) U) (μ' : Kernel T (BoundedlyFiniteMeasure S × U)) (β : Kernel (T × S) U),
      IsMarkovKernel α ∧ IsMarkovKernel μ' ∧ IsMarkovKernel β ∧ IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P ∧
      (∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s) ∧ HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P ∧
      ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left) ((μ' t).bind fun z ↦ (z.1 : Measure S))
        (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t) := by
  exact Kallenberg.Internal.PalmMeasures.exists_iterated_palmKernels hξ hη hζ hν

omit [StandardBorelSpace S] in
/-- [kallenberg2021], Theorem 31.12 (ii) and (iii), with `𝓕 = σ(η)` and `𝓗 = σ(ζ)`. The kernels are
those of `exists_iterated_palmKernels`. (ii) Conditioning on `η` and taking Palm measures commute:
`β (t, s) = α (s, t)` for almost every `(s, t)` for `C_{ξ,η}`. (iii) The Palm measure of `ζ` at `s`
is the mean of `β (t, s)`, for `t` with the Palm measure of `η` at `s`. The book also assumes that
`S` is a standard Borel space; it is not needed once the disintegrations are given. -/
theorem ae_palmKernel_eq_bind_iterated (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hζ : Measurable ζ)
    [SigmaFinite (campbellMeasure ξ η P)] {ν : Measure S} {κ : Kernel S (T × U)}
    (hκ : IsPalmKernel κ ν ξ (fun ω ↦ (η ω, ζ ω)) P) {α : Kernel (S × T) U} [IsMarkovKernel α] (hα : ∀ᵐ s ∂ν, κ s = (κ.fst ⊗ₖ α) s)
    {μ' : Kernel T (BoundedlyFiniteMeasure S × U)} [IsMarkovKernel μ']
    (hμ' : HasCondDistrib (fun ω ↦ ((ξ ω).boundedlyFiniteVersion, ζ ω)) η μ' P) {β : Kernel (T × S) U} [IsMarkovKernel β]
    (hβ : ∀ᵐ t ∂(P.map η), IsPalmKernel (β.comap (Prod.mk t) measurable_prodMk_left) ((μ' t).bind fun z ↦ (z.1 : Measure S))
      (fun z : BoundedlyFiniteMeasure S × U ↦ (z.1 : Measure S)) Prod.snd (μ' t)) :
    (∀ᵐ z ∂(campbellMeasure ξ η P), β (z.2, z.1) = α z) ∧
      (∀ᵐ s ∂ν, κ.snd s = (κ.fst s).bind fun t ↦ β (t, s)) ∧
      ∀ (δ : Kernel S T) (γ : Kernel S U), IsPalmKernel δ ν ξ η P → IsPalmKernel γ ν ξ ζ P →
        ∀ᵐ s ∂ν, γ s = (δ s).bind fun t ↦ β (t, s) := by
  exact Kallenberg.Internal.PalmMeasures.ae_palmKernel_eq_bind_iterated hξ hη hζ hκ hα hμ' hβ

/-- [kallenberg2021], Theorem 31.13 (i): the conditional intensity `E(ξ | η)` and the Palm kernel of
`η` for a supporting measure `ν` exist as σ-finite kernels at the same time, namely when the
Campbell measure is σ-finite. -/
theorem sigmaFinite_campbellMeasure_condIntensity_palmKernel_tfae (hξ : IsRandomMeasure ξ P) (hη : Measurable η) {ν : Measure S}
    (hν : IsSupportingMeasure ν ξ P) :
    List.TFAE [SigmaFinite (campbellMeasure ξ η P), ∃ ρ : Kernel T S, IsConditionalIntensity ρ ξ η P ∧ Kernel.IsJointlySigmaFinite ρ,
      ∃ κ : Kernel S T, IsPalmKernel κ ν ξ η P] := by
  exact Kallenberg.Internal.PalmMeasures.sigmaFinite_campbellMeasure_condIntensity_palmKernel_tfae hξ hη hν

set_option linter.unusedSectionVars false in -- the main statement assumes `[Bornology S]`
omit [LocalizedSpace S] in
/-- [kallenberg2021], Theorem 31.13 (ii): `E(ξ | η) ≪ ν` almost surely iff the Palm measure of `η`
at `s` is absolutely continuous for the law of `η`, for almost every `s`. Then the two kernels have
a common density, measurable on `S × T`. The book also assumes that `ξ` is a random measure and that
`S` is a localized space; neither is needed. -/
theorem ae_condIntensity_absolutelyContinuous_iff_ae_palmKernel_absolutelyContinuous (hη : Measurable η) {ν : Measure S}
    {ρ : Kernel T S} (hρ : IsConditionalIntensity ρ ξ η P) {κ : Kernel S T} (hκ : IsPalmKernel κ ν ξ η P) :
    ((∀ᵐ ω ∂P, ρ (η ω) ≪ ν) ↔ ∀ᵐ s ∂ν, κ s ≪ P.map η) ∧
      ((∀ᵐ ω ∂P, ρ (η ω) ≪ ν) → ∃ f : S × T → ℝ≥0∞, Measurable f ∧ (∀ᵐ ω ∂P, ρ (η ω) = ν.withDensity fun s ↦ f (s, η ω)) ∧
        ∀ᵐ s ∂ν, κ s = (P.map η).withDensity fun t ↦ f (s, t)) := by
  exact Kallenberg.Internal.PalmMeasures.ae_condIntensity_absolutelyContinuous_iff_ae_palmKernel_absolutelyContinuous hη hρ hκ

set_option linter.unusedSectionVars false in -- the main statement assumes `[Bornology S]`
omit [LocalizedSpace S] in
/-- [kallenberg2021], Theorem 31.13 (iii): a measurable function `f ≥ 0` on `S × T` gives the
densities of the conditional intensity with respect to `ν` iff it gives the densities of the Palm
measures of `η` with respect to the law of `η`. The book also assumes that `ξ` is a random measure
and that `S` is a localized space; neither is needed. -/
theorem ae_condIntensity_eq_withDensity_iff_ae_palmKernel_eq_withDensity (hη : Measurable η) {ν : Measure S}
    {ρ : Kernel T S} (hρ : IsConditionalIntensity ρ ξ η P) {κ : Kernel S T} (hκ : IsPalmKernel κ ν ξ η P)
    {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    (∀ᵐ ω ∂P, ρ (η ω) = ν.withDensity fun s ↦ f (s, η ω)) ↔ ∀ᵐ s ∂ν, κ s = (P.map η).withDensity fun t ↦ f (s, t) := by
  exact Kallenberg.Internal.PalmMeasures.ae_condIntensity_eq_withDensity_iff_ae_palmKernel_eq_withDensity hη hρ hκ hf

end Iteration

end Kallenberg

