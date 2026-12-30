/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationConstruction
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping

/-! # Covariation of continuous local martingales

[kallenberg2021], 18.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 18.5: covariation -/

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Theorem 18.5 (ii): `[M, N] = [N, M]`, as an equivalence between the two
relations. -/
theorem isCovariation_comm {M N V : ℝ≥0 → Ω → ℝ} : IsCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P N M V := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_comm

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.5, existence and (i): continuous local martingales `M` and `N` have
a covariation process, which may be taken continuous, `0` at time `0` and of locally finite
variation for every `ω`. -/
theorem exists_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P M N V ∧ ∀ ω, (Continuous fun t ↦ V t ω) ∧ V 0 ω = 0 ∧
      LocallyBoundedVariationOn (fun t ↦ V t ω) Set.univ := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isCovariation h𝓕 hM hN

/-- [kallenberg2021], Theorem 18.5, last assertion: the covariation process is almost surely unique.
-/
theorem isCovariation_unique (h𝓕 : 𝓕.IsCompleteFor P) {M N V V' : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P M N V)
    (hV' : IsCovariation 𝓕 P M N V') : Indistinguishable P V V' := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_unique h𝓕 hM hN hV hV'

/-- [kallenberg2021], Theorem 18.5 (iii): `[a M₁ + b M₂, N] = a [M₁, N] + b [M₂, N]`. -/
theorem isCovariation_linear (h𝓕 : 𝓕.IsCompleteFor P) {M₁ M₂ N V₁ V₂ : ℝ≥0 → Ω → ℝ}
    (hM₁ : IsContinuousLocalMartingale 𝓕 P M₁) (hM₂ : IsContinuousLocalMartingale 𝓕 P M₂)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hV₁ : IsCovariation 𝓕 P M₁ N V₁) (hV₂ : IsCovariation 𝓕 P M₂ N V₂)
    (a b : ℝ) :
    IsCovariation 𝓕 P (fun t ω ↦ a * M₁ t ω + b * M₂ t ω) N fun t ω ↦ a * V₁ t ω + b * V₂ t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_linear h𝓕 hM₁ hM₂ hN hV₁ hV₂ a b

/-- [kallenberg2021], Theorem 18.5 (iv): `[M, N] = [M - M_0, N]`, and also
`[M, N] = [M - M_0, N - N_0]`. The variables `M_0` and `N_0` need not be integrable. -/
theorem isCovariation_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    (IsCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N V) ∧
      (IsCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) (fun t ω ↦ N t ω - N 0 ω) V) := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_sub_initial_iff h𝓕 hM hN

/-- [kallenberg2021], Theorem 18.5 (v): the quadratic variation `[M] = [M, M]` is almost surely
nondecreasing. It has a version which is an increasing process with continuous paths for every `ω`.
-/
theorem isCovariation_self_monotone (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    (∀ V, IsCovariation 𝓕 P M M V → ∀ᵐ ω ∂P, Monotone fun t ↦ V t ω) ∧
      ∃ V, IsCovariation 𝓕 P M M V ∧ IsIncreasingProcess 𝓕 V ∧ ∀ ω, Continuous fun t ↦ V t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_self_monotone h𝓕 hM

/-- [kallenberg2021], Theorem 18.5 (vi): `[M^τ, N] = [M^τ, N^τ] = [M, N]^τ` for every optional time
`τ`. -/
theorem isCovariation_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) (hV : IsCovariation 𝓕 P M N V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess V τ) ∧
      IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ) (stoppedProcess V τ) := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_stoppedProcess h𝓕 hM hN hV hτ

/-- [kallenberg2021], Theorem 18.5 (ii) to (vi), as almost sure equalities between the chosen
versions. -/
theorem covariation_properties (h𝓕 : 𝓕.IsCompleteFor P) {M M' N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM' : IsContinuousLocalMartingale 𝓕 P M')
    (hN : IsContinuousLocalMartingale 𝓕 P N) :
    Indistinguishable P (covariation 𝓕 P M N) (covariation 𝓕 P N M) ∧
      (∀ a b : ℝ, Indistinguishable P (covariation 𝓕 P (fun t ω ↦ a * M t ω + b * M' t ω) N)
        fun t ω ↦ a * covariation 𝓕 P M N t ω + b * covariation 𝓕 P M' N t ω) ∧
      Indistinguishable P (covariation 𝓕 P M N) (covariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N) ∧
      (∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P M M t ω) ∧
      ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime 𝓕 τ →
        Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) N)
            (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ)) ∧
          Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ))
            (stoppedProcess (covariation 𝓕 P M N) τ) := by
  exact Kallenberg.Internal.StochasticCalculus.covariation_properties h𝓕 hM hM' hN

end Covariation

end Kallenberg

