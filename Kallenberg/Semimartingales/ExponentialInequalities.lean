/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.OptionalBracketExponential
public import Kallenberg.Internal.Semimartingales.PoissonExponentialCounterexample
public import Kallenberg.Internal.Semimartingales.PredictableBracketExponential
public import Kallenberg.Internal.Semimartingales.ExponentialMaximumBounds

/-! # Exponential inequalities for local martingales

[kallenberg2021], 20.17, 20.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 20.17 and 20.19: exponential inequalities -/

section Exponential

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 20.19, the process `X`, for `c < 1`: if `M` is a local martingale with
`M_0 = 0` and `|ΔM| ≤ c`, then `exp (M - f (c) [M])` is a super-martingale. Here `Q = [M]`; the
hypotheses imply that `M` is regular and `c ≥ 0`. For `c > 1` this can fail, see
`exists_not_supermartingale_exp_indicator`. -/
theorem supermartingale_exp_sub_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsOptionalCovariation 𝓕 P M M Q) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) (hc₁ : c < 1) :
    Supermartingale (fun t ω ↦ Real.exp (M t ω - optionalExponentCoeff c * Q t ω)) 𝓕 P := by
  exact Kallenberg.Internal.Semimartingales.supermartingale_exp_sub_optionalCovariation h𝓕 hM hM₀ hQ hc hc₁

/-- [kallenberg2021], Lemma 20.19, the process `X`, for `c = 1`: there `f (c) = ∞`, and with
`∞ · 0 = 0` the process `exp (M - f (c) [M])` is `exp M` where `[M] = 0`, and `0` elsewhere. It is a
super-martingale if all jumps of `M` are at least `-1`: it is then at most the Doléans exponential
of `M`, with equality where `[M] = 0`. For larger negative jumps this can fail, see
`exists_not_supermartingale_exp_indicator`. -/
theorem supermartingale_exp_indicator_of_neg_one_le_pathJump (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hjump : ∀ᵐ ω ∂P, ∀ t, -1 ≤ pathJump (fun s ↦ M s ω) t) (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    Supermartingale (fun t ω ↦ {ω | Q t ω = 0}.indicator (fun ω ↦ Real.exp (M t ω)) ω) 𝓕 P := by
  exact Kallenberg.Internal.Semimartingales.supermartingale_exp_indicator_of_neg_one_le_pathJump h𝓕 hM hM₀ hjump hQ

/-- [kallenberg2021], Lemma 20.19, the process `Y`: if `M` is a regular local martingale with
`M_0 = 0` and `|ΔM| ≤ c`, for any constant `c`, then `exp (M - g (c) ⟨M⟩)` is a super-martingale.
Here `R = ⟨M⟩`; it exists, since `M` is a local `L²`-martingale. -/
theorem supermartingale_exp_sub_predictableCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) :
    (∃ R : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M M R) ∧ ∀ R : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M M R →
      Supermartingale (fun t ω ↦ Real.exp (M t ω - predictableExponentCoeff c * R t ω)) 𝓕 P := by
  exact Kallenberg.Internal.Semimartingales.supermartingale_exp_sub_predictableCovariation h𝓕 hM hcad hM₀ hc

/-- [kallenberg2021], Theorem 20.17 (i) (Kallenberg and Sztencel): let `M` be a regular local
martingale with `M_0 = 0`, `|ΔM| ≤ c` and `[M]_∞ ≤ 1` almost surely. Then
`P (M* ≥ r) ≤ 2 exp (-r² / (2 (1 + r c)))` for `r ≥ 0`. Here `M* = sup_t |M_t|` and `Q = [M]`. The
book has an unspecified constant instead of `2`, and assumes `c ≤ 1`, which is not needed. -/
theorem measure_totalSup_ge_le_of_optionalCovariation_le_one (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hQ₁ : ∀ᵐ ω ∂P, terminalValue Q ω ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2 / (2 * (1 + r * c))))) := by
  exact Kallenberg.Internal.Semimartingales.measure_totalSup_ge_le_of_optionalCovariation_le_one h𝓕 hM hcad hM₀ hc hQ hQ₁ hr

/-- [kallenberg2021], Theorem 20.17 (ii), for `c > 0`: let `M` be a regular local martingale with
`M_0 = 0`, `|ΔM| ≤ c` and `⟨M⟩_∞ ≤ 1` almost surely. Then
`P (M* ≥ r) ≤ 2 exp (-r log (1 + r c) / (2 c))` for `r ≥ 0`. Here `R = ⟨M⟩`. The case `c = 0`, where
the bound is read as its limit `2 exp (-r² / 2)`, is `measure_totalSup_ge_le_of_pathJump_eq_zero`.
The condition `c ≤ 1` of the book is not needed. -/
theorem measure_totalSup_ge_le_of_predictableCovariation_le_one (h𝓕 : 𝓕.IsCompleteFor P) {M R : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ} (hc₀ : 0 < c)
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) (hR : IsPredictableCovariation 𝓕 P M M R)
    (hR₁ : ∀ᵐ ω ∂P, terminalValue R ω ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤ ENNReal.ofReal (2 * Real.exp (-(r * Real.log (1 + r * c) / (2 * c)))) := by
  exact Kallenberg.Internal.Semimartingales.measure_totalSup_ge_le_of_predictableCovariation_le_one h𝓕 hM hcad hM₀ hc₀ hc hR hR₁ hr

/-- [kallenberg2021], Theorem 20.17 for `c = 0`, and the remark after it: if a regular local
martingale `M` with `M_0 = 0` has almost surely no jumps, then its paths are almost surely
continuous and `⟨M⟩ = [M]`. If `[M]_∞ ≤ 1` almost surely, then `P (M* ≥ r) ≤ 2 exp (-r² / 2)` for
`r ≥ 0`. Both bounds of the theorem have this limit as `c → 0`. -/
theorem measure_totalSup_ge_le_of_pathJump_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hc : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ M s ω) t = 0) :
    IsContinuousLocalMartingale 𝓕 P M ∧ (IsPredictableCovariation 𝓕 P M M Q ↔ IsOptionalCovariation 𝓕 P M M Q) ∧
      (IsOptionalCovariation 𝓕 P M M Q → (∀ᵐ ω ∂P, terminalValue Q ω ≤ 1) → ∀ r : ℝ, 0 ≤ r →
        P {ω | ENNReal.ofReal r ≤ totalSup M ω} ≤ ENNReal.ofReal (2 * Real.exp (-(r ^ 2 / 2)))) := by
  exact Kallenberg.Internal.Semimartingales.measure_totalSup_ge_le_of_pathJump_eq_zero h𝓕 hM hcad hM₀ hc

end Exponential

/-- For the process `X`, Lemma 20.19 does not hold for any `c > 1`, where `f (c) = ∞`, with the
convention `∞ · 0 = 0`. For example, let `N` be a Poisson process of rate `1`, and
`M_t = c (t - N_t)`. The jumps are `-c`, and `[M] = c² N`. So `X_t = exp (c t)` where `N_t = 0`, and
`X_t = 0` elsewhere, and `E X_t = exp ((c - 1) t) > 1 = X_0` for `t > 0`. -/
theorem exists_not_supermartingale_exp_indicator {c : ℝ} (hc : 1 < c) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (M Q : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsLocalMartingale 𝓕 P M ∧
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧ (∀ᵐ ω ∂P, M 0 ω = 0) ∧ (∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) ∧
          IsOptionalCovariation 𝓕 P M M Q ∧
            ¬ Supermartingale (fun t ω ↦ {ω | Q t ω = 0}.indicator (fun ω ↦ Real.exp (M t ω)) ω) 𝓕 P := by
  exact Kallenberg.Internal.Semimartingales.exists_not_supermartingale_exp_indicator hc

end Kallenberg

