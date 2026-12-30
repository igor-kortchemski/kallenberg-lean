/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts
public import Kallenberg.Internal.Semimartingales.ExponentialCoefficientBounds
public import Kallenberg.Internal.Semimartingales.PoissonNormCounterexample
public import Kallenberg.Internal.Semimartingales.FirstMomentNormComparison
public import Kallenberg.Internal.Semimartingales.MomentNormComparison

/-! # Norm inequalities for local martingales

[kallenberg2021], 20.12, 20.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section FreeChecks

/-- Check of `finiteVariationJumpPart`: for a right-continuous path of locally finite variation,
`A = A^c + A^d`, and `A^d` is a regular path with the same jumps as `A` and no continuous part. -/
theorem isCadlag_finiteVariationJumpPart_and_pathJump_eq {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) (hrc : IsRightContinuous fun t ↦ A t ω) :
    (∀ t, A t ω = finiteVariationContinuousPart A t ω + finiteVariationJumpPart A t ω) ∧
      (IsCadlag fun t ↦ finiteVariationJumpPart A t ω) ∧
      (∀ t, pathJump (fun s ↦ finiteVariationJumpPart A s ω) t = pathJump (fun s ↦ A s ω) t) ∧
      ∀ t, finiteVariationContinuousPart (finiteVariationJumpPart A) t ω = 0 := by
  exact Kallenberg.Internal.Semimartingales.isCadlag_finiteVariationJumpPart_and_pathJump_eq hA hrc

/-- Check of `optionalExponentCoeff` and `predictableExponentCoeff`, from the proof of Lemma 20.19:
both are continuous, at `0` too, and at least `1 / 2`. For `|x| ≤ c < 1`,
`exp (x - f (c) x²) ≤ 1 + x`, and for `|x| ≤ c`, `exp x ≤ 1 + x + g (c) x²`. -/
theorem continuousOn_exponentCoeff_and_exp_le :
    ContinuousOn optionalExponentCoeff (Set.Ico 0 1) ∧ ContinuousOn predictableExponentCoeff (Set.Ici 0) ∧
      (∀ c x : ℝ, c < 1 → |x| ≤ c → 1 / 2 ≤ optionalExponentCoeff c ∧ Real.exp (x - optionalExponentCoeff c * x ^ 2) ≤ 1 + x) ∧
      ∀ c x : ℝ, |x| ≤ c → 1 / 2 ≤ predictableExponentCoeff c ∧ Real.exp x ≤ 1 + x + predictableExponentCoeff c * x ^ 2 := by
  exact Kallenberg.Internal.Semimartingales.continuousOn_exponentCoeff_and_exp_le

end FreeChecks

/-! ### 20.12: norm comparison -/

section NormComparison

/-- [kallenberg2021], Theorem 20.12 (Burkholder, Davis, Gundy): for every `p ≥ 1` there is a
constant `c`, depending on `p` only, such that for every regular local martingale `M` starting at
`0`, with `Q = [M]`, `E M*^p ≤ c E [M]_∞^{p/2}` and `E [M]_∞^{p/2} ≤ c E M*^p`. The expectations are
in `[0, ∞]`. -/
theorem exists_lintegral_totalSup_rpow_le_optionalCovariation {p : ℝ} (hp : 1 ≤ p) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ M Q : ℝ≥0 → Ω → ℝ,
        IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) → IsOptionalCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ p ∂P ≤ c * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ∧
            ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ c * ∫⁻ ω, totalSup M ω ^ p ∂P := by
  exact Kallenberg.Internal.Semimartingales.exists_lintegral_totalSup_rpow_le_optionalCovariation hp

/-- [kallenberg2021], before Theorem 20.12: for `0 < p < 1`, the first inequality fails for every
constant. For example, let `M_t = N_t - λ t` for a Poisson process `N` of rate `λ`, stopped at time
`1`: then `E M*^p ≥ λ^p exp (-λ)` and `E [M]_∞^{p/2} ≤ λ`. -/
theorem not_exists_lintegral_totalSup_rpow_le_of_lt_one {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ¬ ∃ c : ℝ≥0, ∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ M Q : ℝ≥0 → Ω → ℝ,
        IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → (∀ᵐ ω ∂P, M 0 ω = 0) → IsOptionalCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ p ∂P ≤ c * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P := by
  exact Kallenberg.Internal.Semimartingales.not_exists_lintegral_totalSup_rpow_le_of_lt_one hp₀ hp₁

/-- [kallenberg2021], after Theorem 20.12: a regular local martingale `M`, with `Q = [M]`, such that
`E (|M_0| + [M]_∞^{1/2}) < ∞` is a uniformly integrable martingale. The book has `M_0 = 0`. -/
theorem martingale_and_uniformIntegrable_of_lintegral_rpow_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hint : ∫⁻ ω, (‖M 0 ω‖ₑ + terminalValue Q ω ^ (1 / 2 : ℝ)) ∂P < ∞) : Martingale M 𝓕 P ∧ UniformIntegrable M 1 P := by
  exact Kallenberg.Internal.Semimartingales.martingale_and_uniformIntegrable_of_lintegral_rpow_lt_top h𝓕 hM hcad hQ hint

end NormComparison

end Kallenberg

