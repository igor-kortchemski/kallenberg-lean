/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.NovikovCondition
public import Kallenberg.Internal.BrownianCalculus.BrownianExponentialWald
public import Kallenberg.Internal.BrownianCalculus.BrownianDriftRemoval

/-! # Novikov's condition and removal of drift

[kallenberg2021], 19.24 to 19.26. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 19.20 and 19.21: transformation of the drift, preservation properties -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! The same results with no completeness. The measure `Q` need not be absolutely continuous with
respect to `P` on the whole σ-field. The paths are regular for every `ω`. Integrals for `P` are
taken for the filtration completed for `P`, those for `Q` for the filtration completed for `Q`. -/

end Girsanov

/-! ### 19.24 to 19.26: Novikov's condition, Wald's identity, removal of the drift -/

section Novikov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Lemma 19.25 (Wald's identity): let `B` be a real `𝓕`-Brownian motion and `τ`
an optional time with `E exp (τ / 2) < ∞`, where `exp ∞ = ∞`. Then `τ < ∞` almost surely, and
`E exp (B_τ - τ / 2) = 1`. The variable `ξ` stands for the value at `τ = ∞`, which does not matter.
No condition on the filtration is needed. -/
theorem ae_lt_top_and_integral_stoppedValueWithTop_realExponential_eq_one {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hint : ∫⁻ ω, halfExp (τ ω) ∂P < ∞) :
    (∀ᵐ ω ∂P, τ ω < ⊤) ∧ ∀ ξ : Ω → ℝ, ∫ ω, stoppedValueWithTop (realExponential B fun t _ ↦ (t : ℝ)) ξ τ ω ∂P = 1 := by
  exact Kallenberg.Internal.BrownianCalculus.ae_lt_top_and_integral_stoppedValueWithTop_realExponential_eq_one hB hτ hint

variable [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 19.24 (Novikov): let `M` be a real continuous local martingale with
`M_0 = 0` and `R = [M]`. If `E exp ([M]_∞ / 2) < ∞`, then `𝓔(M) = exp (M - [M] / 2)` is a uniformly
integrable martingale. The variable `[M]_∞` has values in `[0, ∞]`, and `exp ∞ = ∞`. -/
theorem martingale_and_uniformIntegrable_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {M R : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hR : IsCovariation 𝓕 P M M R)
    (hint : ∫⁻ ω, halfExp (terminalValue R ω) ∂P < ∞) :
    Martingale (realExponential M R) 𝓕 P ∧ UniformIntegrable (realExponential M R) 1 P := by
  exact Kallenberg.Internal.BrownianCalculus.martingale_and_uniformIntegrable_realExponential h𝓕 hM hM0 hR hint

/-- [kallenberg2021], Corollary 19.26 (Girsanov): let `B` be an `𝓕`-Brownian motion in `ℝ^d` for
`P`, and `V` a progressive process in `ℝ^d` with `E exp (∫_0^∞ |V|² / 2) < ∞`. The integrals
`J i = V^i · B^i` exist, and `𝓔(V · B)_t = exp (∑_i J^i_t - ∫_0^t |V|² / 2)` has an almost sure
limit `ζ` as `t → ∞`. Then (i) `Q = ζ · P` is a probability measure; (ii) `B_t - ∫_0^t V_s ds` is an
`𝓕`-Brownian motion for `Q`, on the whole of `[0, ∞)`. Moreover `𝓔(V · B)` is the density process of
`Q`. -/
theorem isFiltrationBrownianVec_sub_integral_and_isLocalDensity_realExponential (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B) (hV : IsStronglyProgressive 𝓕 V)
    (hint : ∫⁻ ω, halfExp (∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal) ∂P < ∞) :
    (∃ J : Fin d → ℝ≥0 → Ω → ℝ, ∀ i, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ V t ω i) (J i)) ∧
      ∀ J : Fin d → ℝ≥0 → Ω → ℝ, (∀ i, IsStochasticIntegral 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ V t ω i) (J i)) →
        ∀ E : ℝ≥0 → Ω → ℝ, E = realExponential (fun t ω ↦ ∑ i, J i t ω) (fun t ω ↦ ∫ s in Set.Ioc 0 t, ‖V s ω‖ ^ 2 ∂lebesgueNNReal) →
          (∃ ζ : Ω → ℝ, ∀ᵐ ω ∂P, Tendsto (fun t ↦ E t ω) atTop (𝓝 (ζ ω))) ∧
            ∀ ζ : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun t ↦ E t ω) atTop (𝓝 (ζ ω))) →
              IsProbabilityMeasure (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)) ∧
                IsFiltrationBrownianVec 𝓕 (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω))
                  (fun t ω ↦ B t ω - ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal) ∧
                IsLocalDensity 𝓕 P (P.withDensity fun ω ↦ ENNReal.ofReal (ζ ω)) E := by
  exact Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_sub_integral_and_isLocalDensity_realExponential h𝓕 hB hV hint

end Novikov

end Kallenberg

