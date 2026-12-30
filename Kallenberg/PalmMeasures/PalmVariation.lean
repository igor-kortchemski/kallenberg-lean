/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.MovingEvents
public import Kallenberg.Internal.PalmMeasures.PointVariation
public import Kallenberg.Internal.PalmMeasures.ShiftMixture
public import Kallenberg.Internal.PalmMeasures.ShiftVariation
public import Kallenberg.Internal.PalmMeasures.WeightedCampbell
public import Kallenberg.Internal.PalmMeasures.WrongLawShift

/-! # Limits in total variation of averaged laws

[kallenberg2021], 31.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### Limits in total variation, 31.8 -/

section TotalVariation

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}

/-- [kallenberg2021], Theorem 31.8 (i) (Slivnyak, Zähle): let `(ξ, η)` be stationary, with
`0 < ξ̄ < ∞` almost surely, let `(ξ', η')` be a modified Palm version, and let the probability
measures `μ_n` be asymptotically invariant. Then the averaged laws `f ↦ E ∫ f(θ_x (ξ', η')) μ_n(dx)`
tend in total variation to the law of `(ξ, η)`. No ergodicity is needed. The case of `η` alone
follows by projection. -/
theorem tendsto_etvDist_shiftAveragedLaw_map [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariant μ atTop) :
    Tendsto (fun n ↦ etvDist (shiftAveragedLaw (μ n) ξ' η' P') (P.map fun ω ↦ (ξ ω, η ω))) atTop (𝓝 0) := by
  exact Kallenberg.Internal.PalmMeasures.tendsto_etvDist_shiftAveragedLaw_map hξ hst hpos hver hμ

/-- In the setting of [kallenberg2021], Theorem 31.8 (ii) (Slivnyak, Zähle), let `(ξ, η)` be
stationary, with `0 < ξ̄ < ∞` almost surely, and let the weight functions `p_n` be asymptotically
invariant. Then the averaged laws `f ↦ E (ξ p_n)⁻¹ ∫ f(θ_{-x} (ξ, η)) p_n(x) ξ(dx)`, which can have
mass less than `1`, converge in total variation to the modified Palm distribution, the law of every
modified Palm version. Ergodicity is not needed. The case of `η` alone follows by projection. -/
theorem tendsto_etvDist_pointAveragedLaw_modifiedPalmDistribution [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hp : ∀ n, IsWeightFunction (p n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop) :
    Tendsto (fun n ↦ etvDist (pointAveragedLaw (p n) ξ η P) (modifiedPalmDistribution ξ η P)) atTop (𝓝 0) := by
  exact Kallenberg.Internal.PalmMeasures.tendsto_etvDist_pointAveragedLaw_modifiedPalmDistribution hξ hst hpos hp hinv

/-- A counterexample for the reading of [kallenberg2021], Theorem 31.8 (ii), with the shift `θ_x`,
even under joint ergodicity. In the example of `exists_not_tendstoInMeasure_average_vadd_point`, the
averaged law of `η` with `θ_x` has no mass at `0` for every weight function, and the modified Palm
law of `η` is unit mass at `0`. Thus `ν_n`, the averaged law given by its integrals, does not
converge to that law in total variation. -/
theorem exists_not_tendsto_etvDist_average_vadd_point :
    ∃ (T : Type) (_ : MeasurableSpace T) (_ : StandardBorelSpace T) (_ : AddAction (EuclideanSpace ℝ (Fin 1)) T)
      (_ : MeasurableVAdd₂ (EuclideanSpace ℝ (Fin 1)) T) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (EuclideanSpace ℝ (Fin 1))) (η : Ω → T),
      IsProbabilityMeasure P ∧ IsRandomMeasure ξ P ∧ Measurable η ∧
        ErgodicFamily (Measure.vaddPair : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) × T → _)
          (P.map fun ω ↦ (ξ ω, η ω)) ∧
        (∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) ∧
        ∀ (p : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ≥0) (ν : ℕ → Measure T), (∀ n, IsWeightFunction (p n)) →
          (∀ n, ∀ f : T → ℝ≥0∞, Measurable f →
            ∫⁻ t, f t ∂ν n = ∫⁻ ω, (∫⁻ x, p n x ∂ξ ω)⁻¹ * ∫⁻ x, p n x * f (x +ᵥ η ω) ∂ξ ω ∂P) →
          ¬ Tendsto (fun n ↦ etvDist (ν n) ((modifiedPalmDistribution ξ η P).map Prod.snd)) atTop (𝓝 0) := by
  exact Kallenberg.Internal.PalmMeasures.exists_not_tendsto_etvDist_average_vadd_point

end TotalVariation

end Kallenberg
