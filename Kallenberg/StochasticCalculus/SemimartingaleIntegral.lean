/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralChainRule
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.BrownianSemimartingaleIntegral

/-! # Integration with respect to continuous semimartingales

[kallenberg2021], 18.13 to 18.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Before 18.13: the integral for semi-martingales -/

section SemimartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Corollary 18.13: for a progressive process `V`, `V ∈ L(X)` iff
`V² ∈ L([M])` and `V ∈ L(A)`, where `X = M + A` is any canonical decomposition and `Q` any version
of `[M]`. So `L(X)` does not depend on these choices. -/
theorem isSemimartingaleIntegrand_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A Q V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hQ : IsCovariation 𝓕 P M M Q)
    (hV : IsStronglyProgressive 𝓕 V) :
    (IsSemimartingaleIntegrand 𝓕 P X V ↔ IsMartingaleIntegrand 𝓕 P M V ∧ IsVariationIntegrand 𝓕 P A V) ∧
      (IsSemimartingaleIntegrand 𝓕 P X V ↔
        IsVariationIntegrand 𝓕 P Q (fun t ω ↦ V t ω ^ 2) ∧ IsVariationIntegrand 𝓕 P A V) := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegrand_iff h𝓕 hX hQ hV

/-- [kallenberg2021], before Corollary 18.13: for `V` in `L(X)`, the process `V · X` exists, and
`V · X = V · M + V · A` for any canonical decomposition `X = M + A` and any version `I` of `V · M`.
It is a continuous semi-martingale with canonical decomposition `V · M + V · A`. -/
theorem isSemimartingaleIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A V I : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hI : IsStochasticIntegral 𝓕 P M V I)
    (hV : IsVariationIntegrand 𝓕 P A V) :
    IsSemimartingaleIntegral 𝓕 P X V (fun t ω ↦ I t ω + finiteVariationIntegral V A t ω) ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y ↔
        IsContinuousSemimartingaleDecomposition 𝓕 P Y I (finiteVariationIntegral V A) := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_iff h𝓕 hX hI hV

/-- Check of `IsSemimartingaleIntegral`: the integral exists for `V` in `L(X)`, and more generally
for `V` in `L̂(X)`, which contains `L(X)`. -/
theorem exists_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ} :
    (IsSemimartingaleIntegrand 𝓕 P X V → IsExtendedSemimartingaleIntegrand 𝓕 P X V) ∧
      (IsExtendedSemimartingaleIntegrand 𝓕 P X V → ∃ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y) := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleIntegral h𝓕

/-- Check of `IsSemimartingaleIntegral`: the integral is almost surely unique. In particular it does
not depend on the process of `L(X)` that represents `V`. -/
theorem isSemimartingaleIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {X V Y Y' : ℝ≥0 → Ω → ℝ}
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) (hY' : IsSemimartingaleIntegral 𝓕 P X V Y') :
    Indistinguishable P Y Y' := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_unique h𝓕 hY hY'

/-- Check of `IsSemimartingaleIntegrand` and `IsSemimartingaleIntegral`: an adapted process with
continuous paths for every `ω` is in `L(X)`. If the paths are continuous almost surely, the integral
still exists. -/
theorem exists_isSemimartingaleIntegral_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hV : Adapted 𝓕 V) :
    ((∀ ω, Continuous fun t ↦ V t ω) → IsSemimartingaleIntegrand 𝓕 P X V) ∧
      ((∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) → ∃ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y) := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleIntegral_of_continuous h𝓕 hX hV

/-- Check of `IsSemimartingaleIntegral`: for a continuous local martingale it is the integral of
Theorem 18.11, and for a process of locally finite variation it is the Stieltjes integral. -/
theorem isSemimartingaleIntegral_special_cases (h𝓕 : 𝓕.IsCompleteFor P) {V Y : ℝ≥0 → Ω → ℝ} :
    (∀ M : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M → IsMartingaleIntegrand 𝓕 P M V →
      (IsSemimartingaleIntegral 𝓕 P M V Y ↔ IsStochasticIntegral 𝓕 P M V Y)) ∧
      ∀ A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P A (fun _ _ ↦ 0) A → IsVariationIntegrand 𝓕 P A V →
        (IsSemimartingaleIntegral 𝓕 P A V Y ↔ Indistinguishable P Y (finiteVariationIntegral V A)) := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_special_cases h𝓕

/-- Check of `IsSemimartingaleIntegral`: a step process is in `L(X)`, and its integral is the
elementary one. -/
theorem isSemimartingaleIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (V : StepProcess 𝓕) :
    IsSemimartingaleIntegrand 𝓕 P X V.toProcess ∧ IsSemimartingaleIntegral 𝓕 P X V.toProcess (V.integral X) := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_stepProcess h𝓕 hX V

/-- Bilinearity of the integral, for continuous semi-martingales:
`(a U + b V) · X = a (U · X) + b (V · X)` for `U` and `V` in `L(X)`, and
`V · (a X + b X') = a (V · X) + b (V · X')` for `V` in `L(X) ∩ L(X')`. -/
theorem isSemimartingaleIntegral_linear (h𝓕 : 𝓕.IsCompleteFor P) {X X' U V I J J' : ℝ≥0 → Ω → ℝ}
    (hU : IsSemimartingaleIntegrand 𝓕 P X U) (hV : IsSemimartingaleIntegrand 𝓕 P X V)
    (hV' : IsSemimartingaleIntegrand 𝓕 P X' V) (hI : IsSemimartingaleIntegral 𝓕 P X U I)
    (hJ : IsSemimartingaleIntegral 𝓕 P X V J) (hJ' : IsSemimartingaleIntegral 𝓕 P X' V J') (a b : ℝ) :
    (IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) ∧
      IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsSemimartingaleIntegrand 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V ∧
        IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V fun t ω ↦ a * J t ω + b * J' t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_linear h𝓕 hU hV hV' hI hJ hJ' a b

/-- Check of `IsSemimartingaleIntegral`: for an `𝓕`-Brownian motion `B`,
`∫_0^t B dB = (B_t² - t) / 2`. -/
theorem isSemimartingaleIntegral_brownian (h𝓕 : 𝓕.IsCompleteFor P) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    IsSemimartingaleIntegral 𝓕 P B B fun t ω ↦ (B t ω ^ 2 - t) / 2 := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_brownian h𝓕 hB hB𝓕

/-! ### 18.13 to 18.15: dominated convergence, chain rule, optional stopping -/

/-- [kallenberg2021], Corollary 18.13: let `U` be in `L(X)`, and let `W n` and `V` be progressive
processes such that, outside one null set, `W n → V` and `|W n| ≤ U` at all times. Then `W n` and
`V` are in `L(X)`, and `(W n · X - V · X)*_t → 0` in probability for every `t`. The book assumes
that `W n` and `V` are in `L(X)`. -/
theorem tendstoInMeasure_runningSup_integral (h𝓕 : 𝓕.IsCompleteFor P) {X U V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hU : IsSemimartingaleIntegrand 𝓕 P X U) (hV : IsStronglyProgressive 𝓕 V) (hW : ∀ n, IsStronglyProgressive 𝓕 (W n))
    (hlim : ∀ᵐ ω ∂P, ∀ s, Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω)))
    (hbound : ∀ᵐ ω ∂P, ∀ n s, |W n s ω| ≤ U s ω) :
    IsSemimartingaleIntegrand 𝓕 P X V ∧ (∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n)) ∧
      ∀ (Y : ℝ≥0 → Ω → ℝ) (Z : ℕ → ℝ≥0 → Ω → ℝ), IsSemimartingaleIntegral 𝓕 P X V Y →
        (∀ n, IsSemimartingaleIntegral 𝓕 P X (W n) (Z n)) →
          ∀ t, TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y s ω) t) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_runningSup_integral h𝓕 hU hV hW hlim hbound

/-- [kallenberg2021], Corollary 18.13, under the natural weaker hypothesis: almost surely, `W n → V`
and `|W n| ≤ U` almost everywhere for `d[M] + |dA|`, where `X = M + A` is the canonical
decomposition. Convergence almost surely at each fixed time would not be enough. -/
theorem tendstoInMeasure_runningSup_integral_of_ae (h𝓕 : 𝓕.IsCompleteFor P) {X M A U V : ℝ≥0 → Ω → ℝ}
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hU : IsSemimartingaleIntegrand 𝓕 P X U) (hV : IsStronglyProgressive 𝓕 V) (hW : ∀ n, IsStronglyProgressive 𝓕 (W n))
    (hlim : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, Tendsto (fun n ↦ W n s ω) atTop (𝓝 (V s ω)))
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, ∀ n, |W n s ω| ≤ U s ω) :
    IsSemimartingaleIntegrand 𝓕 P X V ∧ (∀ n, IsSemimartingaleIntegrand 𝓕 P X (W n)) ∧
      ∀ (Y : ℝ≥0 → Ω → ℝ) (Z : ℕ → ℝ≥0 → Ω → ℝ), IsSemimartingaleIntegral 𝓕 P X V Y →
        (∀ n, IsSemimartingaleIntegral 𝓕 P X (W n) (Z n)) →
          ∀ t, TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ Z n s ω - Y s ω) t) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_runningSup_integral_of_ae h𝓕 hX hU hV hW hlim hbound

/-- [kallenberg2021], Lemma 18.14: for `V` in `L(X)`, `Y = V · X` and `U` progressive, (i)
`U ∈ L(V · X)` iff `U V ∈ L(X)`; (ii) then `U · (V · X) = (U V) · X`: the two integrals have the
same versions. -/
theorem isSemimartingaleIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {X U V Y : ℝ≥0 → Ω → ℝ}
    (hU : IsStronglyProgressive 𝓕 U) (hV : IsSemimartingaleIntegrand 𝓕 P X V) (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    (IsSemimartingaleIntegrand 𝓕 P Y U ↔ IsSemimartingaleIntegrand 𝓕 P X fun t ω ↦ U t ω * V t ω) ∧
      (IsSemimartingaleIntegrand 𝓕 P Y U → ∀ Z : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegral 𝓕 P Y U Z ↔ IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ U t ω * V t ω) Z) := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_chain_rule h𝓕 hU hV hY

/-- [kallenberg2021], Lemma 18.15: for `V` in `L(X)` and an optional time `τ`,
`(V · X)^τ = V · X^τ = (V 1_{[0, τ]}) · X`. The integrands are in `L(X^τ)` and `L(X)`. -/
theorem isSemimartingaleIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hV : IsSemimartingaleIntegrand 𝓕 P X V) (hY : IsSemimartingaleIntegral 𝓕 P X V Y) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    (IsSemimartingaleIntegrand 𝓕 P (stoppedProcess X τ) V ∧
      IsSemimartingaleIntegral 𝓕 P (stoppedProcess X τ) V (stoppedProcess Y τ)) ∧
      IsSemimartingaleIntegrand 𝓕 P X (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) ∧
        IsSemimartingaleIntegral 𝓕 P X (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω)
          (stoppedProcess Y τ) := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_stoppedProcess h𝓕 hV hY hτ

end SemimartingaleIntegral

end Kallenberg

