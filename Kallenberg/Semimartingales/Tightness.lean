/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.TightSetDensity
public import Kallenberg.Internal.Semimartingales.OptionalTimeTightness

/-! # Tightness and boundedness for semimartingales

[kallenberg2021], 20.23 to 20.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 20.23 to 20.25: tightness and boundedness -/

section Tightness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 20.23: let `K` be a convex set in `L¹(P)` such that the laws of its
elements are tight. Then there is a bounded random variable `ρ > 0` such that the expectations
`E (ρ ξ)`, `ξ ∈ K`, are bounded above. The bound is one-sided: nothing is said of `E |ρ ξ|`. -/
theorem exists_bounded_pos_bddAbove_integral_mul {K : Set (Lp ℝ 1 P)} (hK : Convex ℝ K)
    (htight : IsTightMeasureSet ((fun ξ : Lp ℝ 1 P ↦ P.map ξ) '' K)) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 < ρ ω) ∧ (∃ C : ℝ, ∀ ω, ρ ω ≤ C) ∧
      BddAbove ((fun ξ : Lp ℝ 1 P ↦ ∫ ω, ρ ω * ξ ω ∂P) '' K) := by
  exact Kallenberg.Internal.Semimartingales.exists_bounded_pos_bddAbove_integral_mul hK htight

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Lemma 20.24: let `X` be an adapted process with almost surely right-continuous
paths, such that the laws of the variables `X_τ` are tight, where `τ` runs over the finite optional
times with finitely many values. Then `sup_t |X_t| < ∞` almost surely, over all `t ≥ 0`. Nothing is
asked of the filtration. -/
theorem ae_totalSup_lt_top_of_isTightMeasureSet {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (htight : IsTightMeasureSet {μ : Measure ℝ | ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
      (Set.range τ).Finite ∧ μ = P.map fun ω ↦ X (τ ω) ω}) :
    ∀ᵐ ω ∂P, totalSup X ω < ∞ := by
  exact Kallenberg.Internal.Semimartingales.ae_totalSup_lt_top_of_isTightMeasureSet hX hrc htight

/-- [kallenberg2021], Lemma 20.25: for a finite random variable `ξ` there is a bounded random
variable `ρ > 0` such that `ρ ξ` is integrable. -/
theorem exists_bounded_pos_integrable_mul {ξ : Ω → ℝ} (hξ : Measurable ξ) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 < ρ ω) ∧ (∃ C : ℝ, ∀ ω, ρ ω ≤ C) ∧ Integrable (fun ω ↦ ρ ω * ξ ω) P := by
  exact Kallenberg.Internal.Semimartingales.exists_bounded_pos_integrable_mul hξ

end Tightness

end Kallenberg

