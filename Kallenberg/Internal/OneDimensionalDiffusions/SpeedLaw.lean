/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.OneDimensionalDiffusions.VisibleSpeed
import Kallenberg.Internal.OneDimensionalDiffusions.MatchedSpeed
import Kallenberg.Internal.OneDimensionalDiffusions.MeanComparison
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding

/-! # Auxiliary results: Existence and normalized uniqueness

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- [kallenberg2021], Theorem 33.9 (i): a regular diffusion on a natural scale in `I` has a unique
speed measure. -/
theorem existsUnique_isSpeedMeasure (hP : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P) :
    ∃! ν : Measure ℝ, IsSpeedMeasure I P ν := by
  classical
  obtain ⟨Q, hQreg, hQnat, hMatch, ν, hνQ⟩ := MatchedSpeed.matchLaw hP hs
  have hPQ : P = Q := MeanComparison.equal hP hQreg hs hQnat hMatch
  refine ⟨ν, ?_, ?_⟩
  · rw [hPQ]
    exact hνQ
  · intro ν' hν'
    have huniq : ∀ {μ₁ μ₂ : Measure ℝ}, IsSpeedMeasure I P μ₁ → IsSpeedMeasure I P μ₂ → μ₁ = μ₂ := by
      intro μ₁ μ₂ hμ₁ hμ₂
      ext B hB
      by_cases hex : ∃ e ∈ B, e ∈ closure I \ interior I ∧ IsAbsorbingPoint P (e : EReal)
      · obtain ⟨e, heB, heD, hAbs⟩ := hex
        have htop₁ : ∞ ≤ μ₁ B := by
          rw [← hμ₁.measure_singleton e heD hAbs]
          exact measure_mono (Set.singleton_subset_iff.2 heB)
        have htop₂ : ∞ ≤ μ₂ B := by
          rw [← hμ₂.measure_singleton e heD hAbs]
          exact measure_mono (Set.singleton_subset_iff.2 heB)
        exact (top_le_iff.1 htop₁).trans (top_le_iff.1 htop₂).symm
      · have hBcond : ∀ e ∈ B, e ∈ closure I → e ∈ interior I ∨ IsReflectingPoint P (e : EReal) := by
          intro e heB hecl
          by_cases heint : e ∈ interior I
          · exact Or.inl heint
          · refine Or.inr ?_
            have hnotAbs : ¬ IsAbsorbingPoint P (e : EReal) := by
              intro hAbs
              exact hex ⟨e, heB, ⟨hecl, heint⟩, hAbs⟩
            exact (isReflectingPoint_iff_not_isAbsorbingPoint hP (e : EReal)).1.mpr hnotAbs
        exact measure_eq_of_isTimeChangeMeasure hP hμ₁.toIsTimeChangeMeasure
          hμ₂.toIsTimeChangeMeasure hBcond
    have hνP : IsSpeedMeasure I P ν := by
      rw [hPQ]
      exact hνQ
    exact (huniq hνP hν').symm

end Kallenberg.Internal.OneDimensionalDiffusions
