/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.StochasticEquations.LocalTimeComparison
import Kallenberg.Internal.StochasticEquations.DiffusionModulusCondition
import Kallenberg.LocalTime.LevelRegularity
import Kallenberg.LocalTime.TanakaFormula

/-! # Auxiliary results: Local time of a difference

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

section Difference

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} {σ b₁ b₂ : ℝ → ℝ} {X₁ X₂ : Ω → C(ℝ≥0, Fin 1 → ℝ)}

/-- [kallenberg2021], Lemma 33.4: the local time at `0` of `X₁ - X₂` is almost surely `0` at all
times, for every version `L` of this local time. -/
theorem localTime_sub_eq_zero_of_isSDESolution (hσ : HasDivergentModulus σ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hX₁ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₁) 𝓕 P B X₁) (hX₂ : IsSDESolution (scalarDiffusion σ) (scalarDrift b₂) 𝓕 P B X₂)
    {L : ℝ≥0 → Ω → ℝ} (hL : IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ X₁ ω t 0 - X₂ ω t 0) 0 L) : ∀ᵐ ω ∂P, ∀ t, L t ω = 0 := by
  have hrc : 𝓕.IsRightContinuous := hX₁.isRightContinuous
  have h𝓕 : 𝓕.IsCompleteFor P := hX₁.isCompleteFor
  obtain ⟨J, -, hdec, -⟩ :=
    Kallenberg.Internal.StochasticEquations.exists_decomposition_sub_of_isSDESolution
      (Kallenberg.Internal.StochasticEquations.HasDivergentModulus.measurable hσ) hb₂ hb₁ hX₂ hX₁
  obtain ⟨L', hL'⟩ := Kallenberg.exists_isSemimartingaleLocalTimeField h𝓕 ⟨_, _, hdec⟩
  have hzero := Kallenberg.Internal.StochasticEquations.localTime_zero_eq_zero_of_isSDESolution_sub
    hσ hb₂ hb₁ hX₂ hX₁ hL'
  have huniq := (Kallenberg.exists_isSemimartingaleLocalTime_and_unique h𝓕 ⟨_, _, hdec⟩ 0).2.1
    L (L' 0) hL (hL'.isSemimartingaleLocalTime 0)
  filter_upwards [huniq, hzero] with ω h1 h2 t
  exact (h1 t).trans (h2 t)

end Difference

end Kallenberg.Internal.OneDimensionalDiffusions
