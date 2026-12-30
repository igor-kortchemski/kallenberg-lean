/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.CovariationCauchySchwarz
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationContinuity
public import Kallenberg.Internal.StochasticCalculus.MartingaleMomentBounds
public import Kallenberg.Internal.StochasticCalculus.ElementaryIntegralCovariation
public import Kallenberg.Internal.StochasticCalculus.UniformIntegrability

/-! # Inequalities for continuous local martingales and integrals

[kallenberg2021], 18.6 to 18.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 18.6 to 18.8: continuity, norm comparison, uniform integrability -/

section Norms

/-- [kallenberg2021], Proposition 18.6: for continuous local martingales `M n` starting at `0`, with
quadratic variations `Q n`, `sup_t |M n t| → 0` in probability iff `[M n]_∞ → 0` in probability.
Both variables have values in `[0, ∞]`. -/
theorem tendstoInMeasure_totalSup_iff_terminalValue {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n, IsContinuousLocalMartingale 𝓕 P (M n)) (hM0 : ∀ n, ∀ᵐ ω ∂P, M n 0 ω = 0)
    (hQ : ∀ n, IsCovariation 𝓕 P (M n) (M n) (Q n)) :
    TendstoInMeasure P (fun n ↦ totalSup (M n)) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun n ↦ terminalValue (Q n)) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_totalSup_iff_terminalValue h𝓕 hM hM0 hQ

/-- [kallenberg2021], Theorem 18.7 (Burkholder, Millar, Gundy, Novikov): for every `p > 0` there is
a constant `c`, depending on `p` only, such that for every continuous local martingale `M` starting
at `0`, with quadratic variation `Q`, `E M*^p ≤ c E [M]_∞^{p/2}` and `E [M]_∞^{p/2} ≤ c E M*^p`. The
expectations are in `[0, ∞]`. -/
theorem exists_lintegral_totalSup_rpow_le {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ M Q : ℝ≥0 → Ω → ℝ,
        IsContinuousLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, M 0 ω = 0) → IsCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ p ∂P ≤ c * ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ∧
            ∫⁻ ω, terminalValue Q ω ^ (p / 2) ∂P ≤ c * ∫⁻ ω, totalSup M ω ^ p ∂P := by
  exact Kallenberg.Internal.StochasticCalculus.exists_lintegral_totalSup_rpow_le hp

/-- [kallenberg2021], Corollary 18.8: a continuous local martingale `M`, with quadratic variation
`Q`, such that `E (|M_0| + [M]_∞^{1/2}) < ∞` is a uniformly integrable martingale. -/
theorem martingale_and_uniformIntegrable_of_lintegral_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hQ : IsCovariation 𝓕 P M M Q)
    (hint : ∫⁻ ω, (‖M 0 ω‖ₑ + terminalValue Q ω ^ (1 / 2 : ℝ)) ∂P < ∞) :
    Martingale M 𝓕 P ∧ UniformIntegrable M 1 P := by
  exact Kallenberg.Internal.StochasticCalculus.martingale_and_uniformIntegrable_of_lintegral_lt_top h𝓕 hM hQ hint

end Norms

/-! ### 18.9 and 18.10: Cauchy-type inequalities, covariation of elementary integrals -/

section Inequalities

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 18.9 (i) (Courrège): almost surely, for all `t`,
`|[M, N]_t| ≤ ∫_0^t |d[M, N]| ≤ ([M]_t [N]_t)^{1/2}`. Here `C = [M, N]`, `Q = [M]`, `R = [N]`, and
the middle term is the total variation of `C` on `[0, t]`. -/
theorem ae_enorm_covariation_le (h𝓕 : 𝓕.IsCompleteFor P) {M N C Q R : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (hQ : IsCovariation 𝓕 P M M Q) (hR : IsCovariation 𝓕 P N N R) :
    ∀ᵐ ω ∂P, ∀ t, ‖C t ω‖ₑ ≤ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ∧
      eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ≤
        (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) := by
  exact Kallenberg.Internal.StochasticCalculus.ae_enorm_covariation_le h𝓕 hM hN hC hQ hR

/-- [kallenberg2021], Proposition 18.9 (ii) (Courrège): for product-measurable processes `U` and
`V`, almost surely, for all `t`, `∫_0^t |U V d[M, N]| ≤ ((U² · [M])_t (V² · [N])_t)^{1/2}`, in
`[0, ∞]`. Here `C = [M, N]`, `Q = [M]`, `R = [N]`, and the first integral is for the total variation
measure of `C`. -/
theorem ae_lintegral_enorm_mul_le (h𝓕 : 𝓕.IsCompleteFor P) {M N C Q R : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (hQ : IsCovariation 𝓕 P M M Q) (hR : IsCovariation 𝓕 P N N R)
    {U V : ℝ≥0 → Ω → ℝ} (hU : Measurable (Function.uncurry U)) (hV : Measurable (Function.uncurry V)) :
    ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖U s ω * V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) ≤
      (increasingIntegral (fun s ω ↦ ‖U s ω‖ₑ ^ 2) Q t ω * increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) R t ω) ^
        (1 / 2 : ℝ) := by
  exact Kallenberg.Internal.StochasticCalculus.ae_lintegral_enorm_mul_le h𝓕 hM hN hC hQ hR hU hV

/-- [kallenberg2021], proof of Proposition 18.9 (ii): the exceptional null set does not depend on
the integrands. Almost surely, the inequality holds for all measurable functions `f` and `g` of time
together. -/
theorem ae_forall_lintegral_enorm_mul_le (h𝓕 : 𝓕.IsCompleteFor P) {M N C Q R : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (hQ : IsCovariation 𝓕 P M M Q) (hR : IsCovariation 𝓕 P N N R) :
    ∀ᵐ ω ∂P, ∀ f g : ℝ≥0 → ℝ, Measurable f → Measurable g → ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖f s * g s‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) ≤
        ((∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂pathMeasure fun s ↦ Q s ω) *
          ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂pathMeasure fun s ↦ R s ω) ^ (1 / 2 : ℝ) := by
  exact Kallenberg.Internal.StochasticCalculus.ae_forall_lintegral_enorm_mul_le h𝓕 hM hN hC hQ hR

/-- [kallenberg2021], Lemma 18.10: for continuous local martingales `M` and `N`, with covariation
`C`, and processes `U` and `V` of the class `𝓔`, the elementary integrals `U · M` and `V · N` are
continuous local martingales, and `[U · M, V · N] = (U V) · [M, N]`. The last integral is the
Stieltjes integral, for each `ω`. -/
theorem isCovariation_stepProcess_integral (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) {U V : StepProcess 𝓕} (hU : U.IsElementary) (hV : V.IsElementary) :
    IsContinuousLocalMartingale 𝓕 P (U.integral M) ∧ IsContinuousLocalMartingale 𝓕 P (V.integral N) ∧
      IsCovariation 𝓕 P (U.integral M) (V.integral N)
        (finiteVariationIntegral (fun t ω ↦ U.toProcess t ω * V.toProcess t ω) C) := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_stepProcess_integral h𝓕 hM hN hC hU hV

/-- [kallenberg2021], Lemma 18.10, for all step processes: the steps may be at optional times, and
the coefficients need not be bounded. -/
theorem isCovariation_stepProcess_integral_of_optional (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (U V : StepProcess 𝓕) :
    IsContinuousLocalMartingale 𝓕 P (U.integral M) ∧ IsContinuousLocalMartingale 𝓕 P (V.integral N) ∧
      IsCovariation 𝓕 P (U.integral M) (V.integral N)
        (finiteVariationIntegral (fun t ω ↦ U.toProcess t ω * V.toProcess t ω) C) := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_stepProcess_integral_of_optional h𝓕 hM hN hC U V

end Inequalities

end Kallenberg

