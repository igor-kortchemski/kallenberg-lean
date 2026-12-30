/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.StationaryDelay
public import Kallenberg.Internal.Renewal.PoissonProcess
public import Kallenberg.Internal.Renewal.StationaryOccupation

/-! # Stationary renewal processes

[kallenberg2021], 12.19 and 12.20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 12.19: stationary renewal processes -/

section StationaryRenewal

variable {μ ν : Measure ℝ}

/-- [kallenberg2021], Theorem 12.19 (i): let `ξ` be the renewal process of a walk `X` started at
`0`, with step law `μ` on `[0, ∞)` and mean `m ∈ (0, ∞]`. On an extension of the probability space
there is a delay `α ≥ 0`, independent of `X`, such that `η = δ_α ∗ ξ` is stationary on `[0, ∞)`, iff
`m < ∞`. -/
theorem exists_stationary_delay_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (hlaw : HasLaw (X 1) μ P) (hμ : μ (Set.Iio 0) = 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) :
    (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ AEMeasurable α P' ∧
        (∀ᵐ ω ∂P', 0 ≤ α ω) ∧ IndepFun α (fun ω n ↦ X n (π ω)) P' ∧
        IsStationaryOnHalfLine (fun ω ↦ (Measure.dirac (α ω)).conv (occupationMeasure X (π ω))) P') ↔
      ∫⁻ x, ENNReal.ofReal x ∂μ < ∞ := by
  exact Kallenberg.Internal.Renewal.exists_stationary_delay_iff hX hlaw hμ hpos

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Theorem 12.19 (i) and (ii), for a given renewal process: the renewal process
based on laws `μ`, `ν` on `[0, ∞)`, where `μ` has mean `m ∈ (0, ∞]`, is stationary on `[0, ∞)` iff
`m < ∞` and `ν` is the law with `ν [0, t] = m⁻¹ ∫_0^t μ (s, ∞) ds`. -/
theorem isStationaryOnHalfLine_iff_eq_equilibriumDelay (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ) :
    IsStationaryOnHalfLine (occupationMeasure X) P ↔
      ∫⁻ x, ENNReal.ofReal x ∂μ < ∞ ∧ ν = μ.equilibriumDelay := by
  exact Kallenberg.Internal.Renewal.isStationaryOnHalfLine_iff_eq_equilibriumDelay hX hμ hν hpos

/-- [kallenberg2021], Theorem 12.19 (ii): a stationary renewal process with spacing law `μ` of mean
`m` has intensity `m⁻¹ λ`, and its delay law `ν` satisfies `ν [0, t] = m⁻¹ ∫_0^t μ (s, ∞) ds` for
`t ≥ 0`. -/
theorem occupationIntensity_and_delay_of_isStationaryOnHalfLine (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    (occupationIntensity X P).futureFrom 0 = (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal ∧
      ∀ t : ℝ≥0, ν (Set.Icc 0 (t : ℝ)) =
        (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ * ∫⁻ s in Set.Icc 0 (t : ℝ), μ (Set.Ioi s) := by
  exact Kallenberg.Internal.Renewal.occupationIntensity_and_delay_of_isStationaryOnHalfLine hX hμ hν hpos hst

/-- [kallenberg2021], Theorem 12.19 (ii), uniqueness: two stationary renewal processes with the same
spacing law `μ` have the same law, as random measures. The delays are any variables with values in
`[0, ∞)`, independent of the spacings. -/
theorem identDistrib_of_isStationaryOnHalfLine (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X' : ℕ → Ω' → ℝ} {ν' : Measure ℝ} (hX' : IsRandomWalkFrom X' μ ν' P')
    (hν' : ν' (Set.Iio 0) = 0) (hst' : IsStationaryOnHalfLine (occupationMeasure X') P') :
    IdentDistrib (occupationMeasure X) (occupationMeasure X') P P' := by
  exact Kallenberg.Internal.Renewal.identDistrib_of_isStationaryOnHalfLine hX hμ hν hpos hst hX' hν' hst'

/-- [kallenberg2021], Theorem 12.19 (iii), for the stationary version `η` and not for `ξ`: let `η`
be a stationary renewal process with spacing law `μ` of mean `m`, and delay law `ν`. Equivalent are:
`ν = μ`; `η` is a stationary Poisson process on `[0, ∞)`, of some rate `c > 0`; `η` is such a
process with rate `m⁻¹`; `μ` is exponential with mean `m`. -/
theorem delay_eq_spacing_tfae_isPoissonProcess (hXm : ∀ n, Measurable (X n)) (hX : IsRandomWalkFrom X μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0) (hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ)
    (hst : IsStationaryOnHalfLine (occupationMeasure X) P) :
    [ν = μ,
      ∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess (fun ω ↦ (occupationMeasure X ω).futureFrom 0) (c • lebesgueNNReal) P,
      IsPoissonProcess (fun ω ↦ (occupationMeasure X ω).futureFrom 0)
        ((∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹ • lebesgueNNReal) P,
      μ = expMeasure (∫⁻ x, ENNReal.ofReal x ∂μ)⁻¹.toReal].TFAE := by
  exact Kallenberg.Internal.Renewal.delay_eq_spacing_tfae_isPoissonProcess hXm hX hμ hν hpos hst

end StationaryRenewal

/-! ### 12.20: the stationary occupation measure of a random walk -/

section StationaryOccupation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}

/-- [kallenberg2021], Corollary 12.20: let `X` be a random walk in `ℝ` whose step law `μ` has mean
`m ∈ (0, ∞)`, and whose initial law is the delay law of 12.19 for the law of the first strict
ascending ladder height. Then its occupation measure is stationary on `[0, ∞)`, with intensity
`m⁻¹ λ`. The points in `(-∞, 0)` play no role. -/
theorem isStationaryOnHalfLine_occupationMeasure
    (hX : IsRandomWalkFrom X μ μ.ladderHeightLaw.equilibriumDelay P) (hint : Integrable (fun x : ℝ ↦ x) μ)
    (hpos : 0 < ∫ x, x ∂μ) :
    IsStationaryOnHalfLine (occupationMeasure X) P ∧
      (occupationIntensity X P).futureFrom 0 = (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ • lebesgueNNReal := by
  exact Kallenberg.Internal.Renewal.isStationaryOnHalfLine_occupationMeasure hX hint hpos

end StationaryOccupation

end Kallenberg

