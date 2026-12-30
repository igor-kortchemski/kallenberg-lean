/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Kallenberg.Internal.FunctionalConvergence.MartingaleVariations
public import Kallenberg.Internal.FunctionalConvergence.ClockTimeChange
public import Kallenberg.Internal.FunctionalConvergence.MartingaleVariationConvergence

/-! # Discrete martingale variations and clock time changes

[kallenberg2021], 22.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℕ m} {M : ℕ → Ω → ℝ}

/-- Check of `discreteQuadraticVariation` and `discretePredictableVariation`: for a
square-integrable martingale `M`, the processes `M² - [M]` and `M² - ⟨M⟩` are martingales, as in
continuous time. -/
theorem martingale_sq_sub_discreteQuadraticVariation_and_discretePredictableVariation [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P)
    (h2 : ∀ n, MemLp (M n) 2 P) :
    Martingale (fun n ω ↦ M n ω ^ 2 - (discreteQuadraticVariation M n ω).toReal) 𝓕 P ∧
      Martingale (fun n ω ↦ M n ω ^ 2 - (discretePredictableVariation 𝓕 P M n ω).toReal) 𝓕 P := by
  exact Kallenberg.Internal.FunctionalConvergence.martingale_sq_sub_discreteQuadraticVariation_and_discretePredictableVariation hM h2

/-- Check of `discretePredictableVariation`: for a square-integrable martingale `M`, it is the
predictable part of `M²` in the sense of Mathlib, that is the compensator of `M²` in Doob's
decomposition. -/
theorem toReal_discretePredictableVariation_ae_eq_predictablePart [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P)
    (h2 : ∀ n, MemLp (M n) 2 P) (n : ℕ) :
    (fun ω ↦ (discretePredictableVariation 𝓕 P M n ω).toReal) =ᵐ[P] predictablePart (fun n ω ↦ M n ω ^ 2) 𝓕 P n := by
  exact Kallenberg.Internal.FunctionalConvergence.toReal_discretePredictableVariation_ae_eq_predictablePart hM h2 n

omit m in
/-- Check of `clockTimeChange`: between the `k`-th and the `(k+1)`-st value of the clock, the
process is equal to `M k - M 0`. -/
theorem clockTimeChange_eq_sub_of_le_of_lt {C : ℕ → Ω → ℝ≥0∞} {ω : Ω} (hC : Monotone fun n ↦ C n ω) {t : ℝ≥0} {k : ℕ} (h1 : C k ω ≤ t)
    (h2 : t < C (k + 1) ω) : clockTimeChange C M t ω = M k ω - M 0 ω := by
  exact Kallenberg.Internal.FunctionalConvergence.clockTimeChange_eq_sub_of_le_of_lt hC h1 h2

omit m in
/-- Check of `clockTimeChange`: from the limit of the clock on, the process is equal to
`lim_k M k - M 0`, when this limit exists. -/
theorem clockTimeChange_eq_sub_of_tendsto {C : ℕ → Ω → ℝ≥0∞} {ω : Ω} {t : ℝ≥0} (hC : ∀ n, C n ω ≤ t) {x : ℝ}
    (hx : Tendsto (fun n ↦ M n ω) atTop (𝓝 x)) : clockTimeChange C M t ω = x - M 0 ω := by
  exact Kallenberg.Internal.FunctionalConvergence.clockTimeChange_eq_sub_of_tendsto hC hx

/-- Check of `clockTimeChange`, for the clocks of Theorem 22.17: if the increments of a martingale
`M` are bounded by a constant, then almost surely `M` converges to a finite limit if `[M]_∞ < ∞` or
`⟨M⟩_∞ < ∞`. So the infinite sum which defines the process of Theorem 22.17 converges, almost surely
for all `t` together. -/
theorem ae_exists_tendsto_of_discreteQuadraticVariation_or_discretePredictableVariation [IsProbabilityMeasure P] (hM : Martingale M 𝓕 P) {c : ℝ}
    (hc : ∀ k, ∀ᵐ ω ∂P, |M (k + 1) ω - M k ω| ≤ c) :
    ∀ᵐ ω ∂P, ((⨆ n, discreteQuadraticVariation M n ω) < ∞ ∨ (⨆ n, discretePredictableVariation 𝓕 P M n ω) < ∞) →
      ∃ x, Tendsto (fun n ↦ M n ω) atTop (𝓝 x) := by
  exact Kallenberg.Internal.FunctionalConvergence.ae_exists_tendsto_of_discreteQuadraticVariation_or_discretePredictableVariation hM hc

end Checks

end Kallenberg

