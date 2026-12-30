/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.IntegralQuadraticVariation

/-! # Stochastic integrals with respect to local martingales

[kallenberg2021], 18.11, 18.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 18.11: the martingale integral -/

section MartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 18.11 (Itô, Kunita, Watanabe), existence: for a continuous local
martingale `M` and `V` in `L(M)`, there is a continuous local martingale `V · M`, `0` at time `0`,
with `[V · M, N] = V · [M, N]` for every continuous local martingale `N`. It may be taken continuous
and `0` at time `0` for every `ω`. -/
theorem exists_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsMartingaleIntegrand 𝓕 P M V) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsStochasticIntegral 𝓕 P M V I ∧ ∀ ω, (Continuous fun t ↦ I t ω) ∧ I 0 ω = 0 := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral h𝓕 hM hV

/-- [kallenberg2021], Theorem 18.11, uniqueness: the integral `V · M` is almost surely unique. -/
theorem isStochasticIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hI' : IsStochasticIntegral 𝓕 P M V I') : Indistinguishable P I I' := by
  exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_unique h𝓕 hI hI'

/-- Check of `IsStochasticIntegral`, from the proof of Theorem 18.11: the integral `V · [M, N]`
exists. Almost surely, for every `t`, `∫_0^t |V| |d[M, N]| < ∞`. So the Stieltjes integrals in the
definition have no arbitrary value. -/
theorem isVariationIntegrand_covariation (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : IsMartingaleIntegrand 𝓕 P M V) (hC : IsCovariation 𝓕 P M N C) : IsVariationIntegrand 𝓕 P C V := by
  exact Kallenberg.Internal.StochasticCalculus.isVariationIntegrand_covariation h𝓕 hM hN hV hC

/-- [kallenberg2021], after Theorem 18.11: the integral `V · M` extends the elementary integral.
This holds for all step processes, and in particular for those of the class `𝓔`. -/
theorem isStochasticIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (V : StepProcess 𝓕) :
    IsStochasticIntegral 𝓕 P M V.toProcess (V.integral M) := by
  exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_stepProcess h𝓕 hM V

/-- [kallenberg2021], after Theorem 18.11: the integral `V · M` is linear in `V`. In particular
`a U + b V` is in `L(M)`. -/
theorem isStochasticIntegral_linear_integrand (h𝓕 : 𝓕.IsCompleteFor P) {M U V I J : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M U I) (hJ : IsStochasticIntegral 𝓕 P M V J) (a b : ℝ) :
    IsStochasticIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * I t ω + b * J t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 hI hJ a b

/-- [kallenberg2021], after Theorem 18.11: the integral `V · M` is linear in `M`. In particular `V`
is in `L(a M + b N)` if it is in `L(M)` and in `L(N)`. -/
theorem isStochasticIntegral_linear_integrator (h𝓕 : 𝓕.IsCompleteFor P) {M N V I J : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M V I) (hJ : IsStochasticIntegral 𝓕 P N V J) (a b : ℝ) :
    IsStochasticIntegral 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V fun t ω ↦ a * I t ω + b * J t ω := by
  exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrator h𝓕 hI hJ a b

/-- [kallenberg2021], proof of Lemma 18.12, and formula (5) for general integrands:
`[U · M, V · N] = (U V) · [M, N]`. For `U = V` and `M = N` this is `[V · M] = V² · [M]`. -/
theorem isCovariation_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M N U V I J C : ℝ≥0 → Ω → ℝ}
    (hI : IsStochasticIntegral 𝓕 P M U I) (hJ : IsStochasticIntegral 𝓕 P N V J) (hC : IsCovariation 𝓕 P M N C) :
    IsCovariation 𝓕 P I J (finiteVariationIntegral (fun t ω ↦ U t ω * V t ω) C) := by
  exact Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hI hJ hC

/-- [kallenberg2021], Lemma 18.12: for continuous local martingales `M n`, with quadratic variations
`Q n`, and `V n` in `L(M n)`, `(V n · M n)* → 0` in probability iff `(V n² · [M n])_∞ → 0` in
probability. Both variables have values in `[0, ∞]`. -/
theorem tendstoInMeasure_totalSup_integral_iff (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℕ → ℝ≥0 → Ω → ℝ}
    (hI : ∀ n, IsStochasticIntegral 𝓕 P (M n) (V n) (I n)) (hQ : ∀ n, IsCovariation 𝓕 P (M n) (M n) (Q n)) :
    TendstoInMeasure P (fun n ↦ totalSup (I n)) atTop (fun _ ↦ 0) ↔
      TendstoInMeasure P (fun n ↦ stieltjesLIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n)) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_totalSup_integral_iff h𝓕 hI hQ

end MartingaleIntegral

end Kallenberg

