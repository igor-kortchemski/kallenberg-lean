/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.PredictableGridAllocation
public import Kallenberg.Internal.StochasticIntegrators.ExchangeableSemimartingales
public import Kallenberg.Internal.StochasticIntegrators.DisjointGridApproximation
public import Kallenberg.Internal.StochasticIntegrators.DisjointIntegralConvergence
public import Kallenberg.Internal.StochasticIntegrators.HalfLinePredictableImage
public import Kallenberg.Internal.StochasticIntegrators.UnitIntervalPredictableMap

/-! # Predictable invariance of exchangeable processes

[kallenberg2021], 27.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### 27.16: predictable invariance -/

section PredictableInvariance

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], before Theorem 27.16, implicit, for `I = ℝ₊`: an `𝓕`-exchangeable process with
regular paths is a semi-martingale, for the filtration `𝓕` itself. -/
theorem isVectorSemimartingale_of_isFiltrationExchangeableProcess {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := by
  exact Kallenberg.Internal.StochasticIntegrators.isVectorSemimartingale_of_isFiltrationExchangeableProcess h𝓕 hX hXc

/-- [kallenberg2021], before Theorem 27.16, implicit, for `I = [0, 1]`: an `𝓕`-exchangeable process
with regular paths is a semi-martingale on the closed interval `[0, 1]`: its extension, constant
from the time `1` on, is a semi-martingale for the extended filtration. -/
theorem isVectorSemimartingale_extend_of_isFiltrationExchangeableProcess {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    IsVectorSemimartingale 𝓕.extendUnitInterval P fun t ω i ↦ X (unitInterval.capOne t) ω i := by
  exact Kallenberg.Internal.StochasticIntegrators.isVectorSemimartingale_extend_of_isFiltrationExchangeableProcess h𝓕 hX hXc

/-- [kallenberg2021], Theorem 27.16, for `I = ℝ₊`: let `X` be an `𝓕`-exchangeable process in `ℝᵈ`
with regular paths, and `V` a predictable map from `ℝ₊ × Ω` to `ℝ₊` which almost surely preserves
Lebesgue measure `λ`: `λ ∘ V⁻¹ = λ`. Then the process `(X ∘ V⁻¹)_t = ∫_0^∞ 1 {V_s ≤ t} dX_s` exists,
and every version of it has the law of `X`, as a process: the laws agree on the product σ-field,
that is, for all finite sets of times. -/
theorem exists_isPredictableImage_and_identDistrib {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {V : ℝ≥0 → Ω → ℝ≥0} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, lebesgueNNReal.map (fun s ↦ V s ω) = lebesgueNNReal) :
    (∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImage 𝓕 P X V Y) ∧
      ∀ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImage 𝓕 P X V Y →
        IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ X t ω) P P := by
  exact Kallenberg.Internal.StochasticIntegrators.exists_isPredictableImage_and_identDistrib h𝓕 hX hXc hV hVmap

/-- [kallenberg2021], Theorem 27.16, for `I = [0, 1]`: let `X` be an `𝓕`-exchangeable process in
`ℝᵈ` on `[0, 1]` with regular paths, and `V` a predictable map from `[0, 1] × Ω` to `[0, 1]` which
almost surely preserves Lebesgue measure `λ`: `λ ∘ V⁻¹ = λ`. Then the process
`(X ∘ V⁻¹)_t = ∫_0^1 1 {V_s ≤ t} dX_s` exists, and every version of it has the law of `X`, as a
process. -/
theorem exists_isPredictableImageOnUnitInterval_and_identDistrib {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P) (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {V : I → Ω → I} (hV : IsStronglyPredictable 𝓕 V)
    (hVmap : ∀ᵐ ω ∂P, (volume : Measure I).map (fun s ↦ V s ω) = volume) :
    (∃ Y : I → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImageOnUnitInterval 𝓕 P X V Y) ∧
      ∀ Y : I → Ω → EuclideanSpace ℝ (Fin d), IsPredictableImageOnUnitInterval 𝓕 P X V Y →
        IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ X t ω) P P := by
  exact Kallenberg.Internal.StochasticIntegrators.exists_isPredictableImageOnUnitInterval_and_identDistrib h𝓕 hX hXc hV hVmap

end PredictableInvariance

end Kallenberg

