/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PredictableCovariationExistence
public import Kallenberg.Internal.Semimartingales.PredictableCovariationAlgebra
public import Kallenberg.Internal.Semimartingales.ContinuousBracketAgreement
public import Kallenberg.Internal.Semimartingales.PredictableBracketCauchySchwarz
public import Kallenberg.Internal.Semimartingales.LenglartMaximalInequality

/-! # Predictable covariation of local martingales

[kallenberg2021], 20.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 20.1: predictable covariation -/

section PredictableCovariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], start of Chapter 20, and proof of Proposition 20.1: local `L²`-martingales `M`
and `N` have a predictable covariation `⟨M, N⟩`, and it is almost surely unique. -/
theorem exists_isPredictableCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) :
    (∃ V : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M N V) ∧
      ∀ V V' : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M N V → IsPredictableCovariation 𝓕 P M N V' →
        Indistinguishable P V V' := by
  exact Kallenberg.Internal.Semimartingales.exists_isPredictableCovariation_and_unique h𝓕 hM hN

/-- [kallenberg2021], start of Chapter 20: for a local `L²`-martingale `M`, the process `M²` is a
local sub-martingale. The predictable quadratic variation `⟨M⟩ = ⟨M, M⟩` is its compensator, in the
sense of Chapter 10. -/
theorem isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) :
    IsLocalSubmartingale 𝓕 P (fun t ω ↦ M t ω ^ 2) ∧
      ∃ Q : ℝ≥0 → Ω → ℝ, IsCompensator 𝓕 P (fun t ω ↦ M t ω ^ 2) Q ∧
        ∀ V : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M M V ↔ Indistinguishable P V Q := by
  exact Kallenberg.Internal.Semimartingales.isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM

/-- [kallenberg2021], start of Chapter 20, the polarization formula: `4 ⟨M, N⟩ = ⟨M + N⟩ - ⟨M - N⟩`.
-/
theorem isPredictableCovariation_polarization (h𝓕 : 𝓕.IsCompleteFor P) {M N S D : ℝ≥0 → Ω → ℝ}
    (hS : IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω + N t ω) (fun t ω ↦ M t ω + N t ω) S)
    (hD : IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - N t ω) (fun t ω ↦ M t ω - N t ω) D) :
    IsPredictableCovariation 𝓕 P M N fun t ω ↦ (S t ω - D t ω) / 4 := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_polarization h𝓕 hS hD

/-- [kallenberg2021], start of Chapter 20: for continuous local martingales, `⟨M, N⟩ = [M, N]`: the
two relations are the same. The variables `M_0` and `N_0` need not be integrable. -/
theorem isPredictableCovariation_iff_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) (V : ℝ≥0 → Ω → ℝ) :
    IsPredictableCovariation 𝓕 P M N V ↔ IsCovariation 𝓕 P M N V := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_iff_isCovariation h𝓕 hM hN V

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Proposition 20.1 (i), symmetry: `⟨M, N⟩ = ⟨N, M⟩`, as an equivalence between
the two relations. -/
theorem isPredictableCovariation_comm {M N V : ℝ≥0 → Ω → ℝ} :
    IsPredictableCovariation 𝓕 P M N V ↔ IsPredictableCovariation 𝓕 P N M V := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_comm

/-- [kallenberg2021], Proposition 20.1 (i), bilinearity: `⟨a M₁ + b M₂, N⟩ = a ⟨M₁, N⟩ + b ⟨M₂, N⟩`.
-/
theorem isPredictableCovariation_linear (h𝓕 : 𝓕.IsCompleteFor P) {M₁ M₂ N V₁ V₂ : ℝ≥0 → Ω → ℝ}
    (hV₁ : IsPredictableCovariation 𝓕 P M₁ N V₁) (hV₂ : IsPredictableCovariation 𝓕 P M₂ N V₂) (a b : ℝ) :
    IsPredictableCovariation 𝓕 P (fun t ω ↦ a * M₁ t ω + b * M₂ t ω) N fun t ω ↦ a * V₁ t ω + b * V₂ t ω := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_linear h𝓕 hV₁ hV₂ a b

/-- [kallenberg2021], Proposition 20.1 (i), last assertion: `⟨M, N⟩ = ⟨M - M_0, N⟩`, and also
`⟨M, N⟩ = ⟨M - M_0, N - N_0⟩`. -/
theorem isPredictableCovariation_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) :
    (IsPredictableCovariation 𝓕 P M N V ↔ IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) N V) ∧
      (IsPredictableCovariation 𝓕 P M N V ↔
        IsPredictableCovariation 𝓕 P (fun t ω ↦ M t ω - M 0 ω) (fun t ω ↦ N t ω - N 0 ω) V) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_sub_initial_iff h𝓕 hM hN

/-- [kallenberg2021], Proposition 20.1 (ii): `⟨M⟩ = ⟨M, M⟩` is almost surely nondecreasing. -/
theorem ae_monotone_of_isPredictableCovariation_self (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hQ : IsPredictableCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
  exact Kallenberg.Internal.Semimartingales.ae_monotone_of_isPredictableCovariation_self h𝓕 hM hQ

/-- [kallenberg2021], Proposition 20.1 (iii): almost surely, for all `t`,
`|⟨M, N⟩_t| ≤ ∫_0^t |d⟨M, N⟩| ≤ (⟨M⟩_t ⟨N⟩_t)^{1/2}`. Here `C = ⟨M, N⟩`, `Q = ⟨M⟩`, `R = ⟨N⟩`, and
the middle term is the total variation of `C` on `[0, t]`. -/
theorem ae_enorm_predictableCovariation_le (h𝓕 : 𝓕.IsCompleteFor P) {M N C Q R : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hC : IsPredictableCovariation 𝓕 P M N C)
    (hQ : IsPredictableCovariation 𝓕 P M M Q) (hR : IsPredictableCovariation 𝓕 P N N R) :
    ∀ᵐ ω ∂P, ∀ t, ‖C t ω‖ₑ ≤ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ∧
      eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ≤
        (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) := by
  exact Kallenberg.Internal.Semimartingales.ae_enorm_predictableCovariation_le h𝓕 hM hN hC hQ hR

/-- [kallenberg2021], Proposition 20.1 (iv): `⟨M, N⟩^τ = ⟨M^τ, N⟩ = ⟨M^τ, N^τ⟩` for every optional
time `τ`. -/
theorem isPredictableCovariation_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hV : IsPredictableCovariation 𝓕 P M N V)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalL2Martingale 𝓕 P (stoppedProcess M τ) ∧
      IsPredictableCovariation 𝓕 P (stoppedProcess M τ) N (stoppedProcess V τ) ∧
        IsPredictableCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess N τ) (stoppedProcess V τ) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_stoppedProcess h𝓕 hM hN hV hτ

/-- [kallenberg2021], Proposition 20.1 (v): for local `L²`-martingales `M n`, if `⟨M n⟩_∞ → 0` in
probability, then `sup_t |M n t - M n 0| → 0` in probability. Both variables have values in
`[0, ∞]`. The converse fails for processes with jumps. -/
theorem tendstoInMeasure_totalSup_of_predictableCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℕ → ℝ≥0 → Ω → ℝ}
    (hM : ∀ n, IsLocalL2Martingale 𝓕 P (M n)) (hQ : ∀ n, IsPredictableCovariation 𝓕 P (M n) (M n) (Q n))
    (hlim : TendstoInMeasure P (fun n ↦ terminalValue (Q n)) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ↦ totalSup fun t ω ↦ M n t ω - M n 0 ω) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.Semimartingales.tendstoInMeasure_totalSup_of_predictableCovariation h𝓕 hM hQ hlim

end PredictableCovariation

end Kallenberg

