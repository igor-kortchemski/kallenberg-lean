/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.TimeChangedFiltration
public import Kallenberg.Internal.StochasticCalculus.TimeChangeDecomposition
public import Kallenberg.Internal.StochasticCalculus.ExponentialSmoothing
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralCharacterization
public import Kallenberg.Internal.StochasticCalculus.TimeChangedIntegral
public import Kallenberg.Internal.StochasticCalculus.ParameterizedStochasticIntegrals

/-! # Approximation and time change for stochastic integrals

[kallenberg2021], 18.22 to 18.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 18.22 and 18.23: uniqueness of the integral, approximation by step processes -/

section Approximation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.22: the integral `V ↦ V · M` is the almost surely unique linear
extension to `L(M)` of the elementary integral on `𝓔` such that, for any `t > 0`,
`(V n² · [M])_t → 0` in probability implies `(V n · M)*_t → 0` in probability. That is, a map `Φ`
has these properties iff `Φ V` is a version of `V · M` for every `V` in `L(M)`; and there is such a
map. -/
theorem isContinuousLinearIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousLinearIntegral 𝓕 P M Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousLinearIntegral 𝓕 P M Φ ↔
        ∀ V : ℝ≥0 → Ω → ℝ, IsMartingaleIntegrand 𝓕 P M V → IsStochasticIntegral 𝓕 P M V (Φ V) := by
  exact Kallenberg.Internal.StochasticCalculus.isContinuousLinearIntegral_iff h𝓕 hM

/-- [kallenberg2021], Lemma 18.23: for a continuous semi-martingale `X = M + A`, with `Q = [M]`, and
`V` in `L(X)`, there are processes `W n` of the class `𝓔` such that, almost surely, for all `t`
together, `((W n - V)² · [M])_t + ((W n - V) · A)*_t → 0`. Moreover `∫_0^t |W n - V| |dA| → 0`,
which is stronger for the second term. -/
theorem exists_isElementary_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {X M A Q V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsSemimartingaleIntegrand 𝓕 P X V) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ 2) Q t ω +
        runningSup (finiteVariationIntegral (fun s ω ↦ (W n).toProcess s ω - V s ω) A) t ω) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫⁻ s in Set.Ioc 0 t, ‖(W n).toProcess s ω - V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω))
        atTop (𝓝 0) := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isElementary_tendsto h𝓕 hX hQ hV

end Approximation

/-! ### 18.24: random time change -/

section TimeChange

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {τ : ℝ≥0 → Ω → ℝ≥0}

/-- [kallenberg2021], before Theorem 18.24: if `𝓕` is right-continuous, so is the induced filtration
`𝓖 s = 𝓕_{τ s}` of a finite random time change. If `𝓕` is complete, so is `𝓖`. -/
theorem isRightContinuous_and_isCompleteFor_timeChange (hτ : IsFiniteTimeChange 𝓕 τ) :
    (𝓕.IsRightContinuous → hτ.filtration.IsRightContinuous) ∧
      (𝓕.IsCompleteFor P → hτ.filtration.IsCompleteFor P) := by
  exact Kallenberg.Internal.StochasticCalculus.isRightContinuous_and_isCompleteFor_timeChange hτ

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.24 (i) (Kazamaki), the decomposition: if `X = M + A` is a
`τ`-continuous semi-martingale for `𝓕`, then `X ∘ τ` is a continuous semi-martingale for `𝓖`, with
canonical decomposition `M ∘ τ + A ∘ τ`. -/
theorem isContinuousSemimartingaleDecomposition_timeChange (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ)
    {X M A : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hXτ : IsTimeChangeContinuous P τ X) :
    IsContinuousSemimartingaleDecomposition hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ M (τ s ω) ω)
      fun s ω ↦ A (τ s ω) ω := by
  exact Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingaleDecomposition_timeChange h𝓕 hτ hX hXτ

/-- [kallenberg2021], Theorem 18.24 (i), the covariation: `[X ∘ τ, Y ∘ τ] = [X, Y] ∘ τ` for
`τ`-continuous semi-martingales. For `Y = X` this is `[X ∘ τ] = [X] ∘ τ`. -/
theorem isSemimartingaleCovariation_timeChange (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ)
    {X Y C : ℝ≥0 → Ω → ℝ} (hXτ : IsTimeChangeContinuous P τ X) (hYτ : IsTimeChangeContinuous P τ Y)
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    IsSemimartingaleCovariation hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ Y (τ s ω) ω)
      fun s ω ↦ C (τ s ω) ω := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_timeChange h𝓕 hτ hXτ hYτ hC

/-- [kallenberg2021], Theorem 18.24 (ii): if `X` is a `τ`-continuous semi-martingale and `V` is in
`L(X)`, then `V ∘ τ` is in `L̂(X ∘ τ)` for `𝓖`, and `(V ∘ τ) · (X ∘ τ) = (V · X) ∘ τ`. -/
theorem isSemimartingaleIntegral_timeChange (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ)
    {X V Y : ℝ≥0 → Ω → ℝ} (hXτ : IsTimeChangeContinuous P τ X) (hV : IsSemimartingaleIntegrand 𝓕 P X V)
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    IsExtendedSemimartingaleIntegrand hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ V (τ s ω) ω) ∧
      IsSemimartingaleIntegral hτ.filtration P (fun s ω ↦ X (τ s ω) ω) (fun s ω ↦ V (τ s ω) ω)
        fun s ω ↦ Y (τ s ω) ω := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_timeChange h𝓕 hτ hXτ hV hY

end TimeChange

/-! ### 18.25: dependence on a parameter -/

section Parameter

/-- [kallenberg2021], Theorem 18.25 (Doléans, Stricker, Yor): let `S` be a measurable space, `X` a
continuous semi-martingale and `V` a progressive process on `S × ℝ₊` with `V s` in `L(X)` for every
`s`. Then there is a progressive process `Y` on `S × ℝ₊` such that, for every `s`, `Y s` is a
version of `V s · X`, continuous almost surely. The null sets may depend on `s`. -/
theorem exists_isParamProgressive_integral {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V)
    (hVX : ∀ s, IsSemimartingaleIntegrand 𝓕 P X (V s)) :
    ∃ Y : S → ℝ≥0 → Ω → ℝ, IsParamProgressive 𝓕 Y ∧
      ∀ s, (∀ᵐ ω ∂P, Continuous fun t ↦ Y s t ω) ∧ IsSemimartingaleIntegral 𝓕 P X (V s) (Y s) := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isParamProgressive_integral h𝓕 hX hV hVX

end Parameter

end Kallenberg

