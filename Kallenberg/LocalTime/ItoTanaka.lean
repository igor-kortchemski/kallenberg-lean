/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Kallenberg.Internal.LocalTime.ItoTanakaSimultaneousVersions
public import Kallenberg.Internal.LocalTime.ItoFormulaAbsolutelyContinuous
public import Kallenberg.Internal.LocalTime.ConvexDerivativeLocalTimeJumps

/-! # Itô and Tanaka formulas

[kallenberg2021], 29.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 29.2: the reflection lemma of Skorohod -/

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### 29.5: occupation density and the formula of Itô and Tanaka -/

/-- [kallenberg2021], Theorem 29.5 (ii) (Meyer, Wang): for `f = g - k` with `g` and `k` convex,
`f (X_t) - f (X_0) = ∫_0^t f'(X-) dX + (1/2) ∫ L_t^x μ_f (dx)`, almost surely at all times together,
where `f'(x-)` is the left derivative and `μ_f = μ_g - μ_k`. The null set may depend on `f`, since
`I` is any version of the integral; see `exists_isSemimartingaleIntegral_and_ito_tanaka_formula` for
one null set for all `f`. The integrals over the levels are almost surely finite, since `x ↦ L_t^x`
is bounded and vanishes outside a bounded set. -/
theorem ito_tanaka_formula (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) {f g k : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k)
    (hf : ∀ x, f x = g x - k x)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin f (Set.Iio (X t ω)) (X t ω)) I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      I t ω + 1 / 2 * (∫ x, L x t ω ∂hg.secondDerivMeasure - ∫ x, L x t ω ∂hk.secondDerivMeasure) := by
  exact Kallenberg.Internal.LocalTime.ito_tanaka_formula h𝓕 hL hg hk hf hI

/-- [kallenberg2021], Theorem 29.5 (ii), with one null set for all functions: there are versions
`J f` of the integrals `f'(X-) · X`, for all the differences `f` of two convex functions, such that
the formula holds outside one null set for all `f` and all `t` together. -/
theorem exists_isSemimartingaleIntegral_and_ito_tanaka_formula (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) :
    ∃ J : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ,
      (∀ f g k : ℝ → ℝ, ConvexOn ℝ Set.univ g → ConvexOn ℝ Set.univ k → (∀ x, f x = g x - k x) →
        IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin f (Set.Iio (X t ω)) (X t ω)) (J f)) ∧
      ∀ᵐ ω ∂P, ∀ (f g k : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k), (∀ x, f x = g x - k x) →
        ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
          J f t ω + 1 / 2 * (∫ x, L x t ω ∂hg.secondDerivMeasure - ∫ x, L x t ω ∂hk.secondDerivMeasure) := by
  exact Kallenberg.Internal.LocalTime.exists_isSemimartingaleIntegral_and_ito_tanaka_formula h𝓕 hL

/-- [kallenberg2021], Theorem 29.5, last assertion: Itô's formula
`f (X_t) = f (X_0) + ∫_0^t f'(X) dX + (1/2) ∫_0^t f''(X) d[X]` holds for `f` of class `C¹` on `ℝ`
whose derivative is absolutely continuous on bounded intervals, with any density `f''`. The density
is only determined almost everywhere, and it need not be locally bounded. By part (i) the last
integral is almost surely finite and does not depend on its choice. -/
theorem ito_formula_of_absolutelyContinuous_deriv (h𝓕 : 𝓕.IsCompleteFor P) {X I Q : ℝ≥0 → Ω → ℝ} {f f'' : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hf'' : LocallyIntegrable f'') (hac : ∀ a b : ℝ, deriv f b - deriv f a = ∫ x in a..b, f'' x)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ deriv f (X t ω)) I) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    Indistinguishable P (fun t ω ↦ f (X t ω)) fun t ω ↦
      f (X 0 ω) + I t ω + 1 / 2 * finiteVariationIntegral (fun s ω' ↦ f'' (X s ω')) Q t ω := by
  exact Kallenberg.Internal.LocalTime.ito_formula_of_absolutelyContinuous_deriv h𝓕 hf hf'' hac hI hQ

/-- [kallenberg2021], after Theorem 29.5: the formula of part (ii) also holds with the right
derivative of `f` and the left-continuous version `L_t^{x-}` of the local times. The measures `μ_g`
and `μ_k` are the same. This is the form for one fixed function `f`, with any version of the
integral: the null set may depend on `f`. -/
theorem ito_tanaka_formula_rightDeriv (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) {f g k : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hk : ConvexOn ℝ Set.univ k)
    (hf : ∀ x, f x = g x - k x)
    (hI : IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ derivWithin f (Set.Ioi (X t ω)) (X t ω)) I) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) - f (X 0 ω) =
      I t ω + 1 / 2 * (∫ x, Function.leftLim (fun y ↦ L y t ω) x ∂hg.secondDerivMeasure -
        ∫ x, Function.leftLim (fun y ↦ L y t ω) x ∂hk.secondDerivMeasure) := by
  exact Kallenberg.Internal.LocalTime.ito_tanaka_formula_rightDeriv h𝓕 hL hg hk hf hI

end Stochastic

end Kallenberg

