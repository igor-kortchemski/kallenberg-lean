/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.IncreasingLaw
public import Kallenberg.Internal.Semimartingales.ShapeTransfer
public import Kallenberg.Internal.Semimartingales.SymmetricLaw
public import Kallenberg.Semimartingales.TangentialConstruction
public import Kallenberg.Semimartingales.TangentialMaxima

/-! # Comparison of the maxima of weakly tangential processes

[kallenberg2021], 16.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace Kallenberg

/-! ### 16.24: comparison of weakly tangential processes -/

/-- [kallenberg2021], Corollary 16.24, for increasing processes: Theorem 16.22 remains true for
weakly tangential processes `X` and `Y`, on two filtered probability spaces, if `X_0` and `Y_0` have
the same law. No joint law of the initial value and of the characteristics is needed. -/
theorem exists_lintegral_totalSup_le_of_isWeaklyTangential_of_monotone (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
        {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓖 : Filtration ℝ≥0 m'} [𝓖.IsRightContinuous],
        𝓕.IsCompleteFor P → 𝓖.IsCompleteFor P' → ∀ (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ),
          IsWeaklyTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) 𝓖 P' (fun t ω ↦ !₂[Y t ω]) → IdentDistrib (X 0) (Y 0) P P' →
            (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) → (∀ᵐ ω ∂P', Monotone fun t ↦ Y t ω) →
              ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ∧
                ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  exact Kallenberg.Internal.Semimartingales.exists_lintegral_totalSup_le_of_isWeaklyTangential_of_monotone c

/-- [kallenberg2021], Corollary 16.24, for locally symmetric processes, here in `ℝᵈ`: Theorem 16.22
remains true for weakly tangential processes `X` and `Y`, on two filtered probability spaces, if
`X_0` and `Y_0` have the same law. If `X` is locally symmetric, so is `Y`. -/
theorem exists_lintegral_totalSup_le_of_isWeaklyTangential_of_isLocallySymmetric (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
        {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓖 : Filtration ℝ≥0 m'} [𝓖.IsRightContinuous],
        𝓕.IsCompleteFor P → 𝓖.IsCompleteFor P' →
          ∀ (d : ℕ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
            IsWeaklyTangential 𝓕 P X 𝓖 P' Y → IdentDistrib (X 0) (Y 0) P P' → IsLocallySymmetric 𝓕 P X →
              ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ∧
                ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  exact Kallenberg.Internal.Semimartingales.exists_lintegral_totalSup_le_of_isWeaklyTangential_of_isLocallySymmetric c

end Kallenberg
