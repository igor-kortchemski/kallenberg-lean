/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.Internal.RandomWalk.Fluctuations

/-! # Fluctuations of random walks

[kallenberg2021], 12.14 and 12.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### 12.14 and 12.15: fluctuations -/

section Fluctuations

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Proposition 12.14: for a real random walk whose steps are not almost surely
`0`, exactly one of three cases occurs. (i) `X_n → ∞` a.s. and `E τ₁ < ∞`; (ii) `X_n → -∞` a.s. and
`E τ₁⁻ < ∞`; (iii) the upper limits of `X_n` and of `-X_n` are `∞` a.s., and `E σ₁ = E σ₁⁻ = ∞`.
Here `τ₁`, `τ₁⁻` are the first strict ascending and descending ladder times, and `σ₁`, `σ₁⁻` the
weak ones. The expectations are in `[0, ∞]`, and a time that is infinite with positive probability
has mean `∞`. -/
theorem existsUnique_fluctuation_case (hX : IsRandomWalk X P) (hnd : ¬ X 1 =ᵐ[P] 0) :
    ∃! i : Fin 3, (![
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧ ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P < ∞,
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) ∧ ∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P < ∞,
      (∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤ ∧
          limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤) ∧
        ∫⁻ ω, (weakAscTime X 1 ω : ℝ≥0∞) ∂P = ∞ ∧ ∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P = ∞] :
      Fin 3 → Prop) i := by
  exact Kallenberg.Internal.RandomWalk.existsUnique_fluctuation_case hX hnd

/-- [kallenberg2021], Proposition 12.15 (i): for a real random walk whose steps are not almost
surely `0` and have mean `0`, the upper limits of `X_n` and of `-X_n` are almost surely `∞`. -/
theorem ae_limsup_eq_top_of_integral_eq_zero (hX : IsRandomWalk X P) (hnd : ¬ X 1 =ᵐ[P] 0)
    (hint : Integrable (X 1) P) (hmean : ∫ ω, X 1 ω ∂P = 0) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤ ∧
      limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤ := by
  exact Kallenberg.Internal.RandomWalk.ae_limsup_eq_top_of_integral_eq_zero hX hnd hint hmean

/-- [kallenberg2021], Proposition 12.15 (ii): let `X` be a real random walk with `E X₁ ∈ (0, ∞]`,
that is `E X₁⁻ < ∞` and `E X₁⁻ < E X₁⁺`. Then `X_n → ∞` a.s., the first strict ascending ladder time
`τ₁` has a finite mean, and `E X_{τ₁} = E τ₁ · E X₁`, where both sides may be `∞`. The difference of
`E X₁⁺` and `E X₁⁻` in `[0, ∞]` is `E X₁`. The time `τ₁` is almost surely finite and `X_{τ₁} > 0`
a.s., so the left side is the expectation of `X_{τ₁}` in `[0, ∞]`. -/
theorem ae_tendsto_atTop_and_lintegral_ladderHeight (hX : IsRandomWalk X P)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∞)
    (hpos : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧
      ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P < ∞ ∧
      ∫⁻ ω, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P =
        (∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P) *
          (∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P - ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P) := by
  exact Kallenberg.Internal.RandomWalk.ae_tendsto_atTop_and_lintegral_ladderHeight hX hneg hpos

/-- [kallenberg2021], Proposition 12.15 (iii): let `X` be a real random walk with
`E X₁⁺ = E X₁⁻ = ∞`. Then `E X_{τ₁} = ∞` and `E X_{τ₁⁻} = -∞`, for the first strict ascending and
descending ladder times. The expectations are over the events `τ₁ < ∞` and `τ₁⁻ < ∞` only, where the
heights are positive and negative, almost surely. This is stronger than any version with an infinite
height at an infinite time. -/
theorem setLIntegral_ladderHeight_eq_top (hX : IsRandomWalk X P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P = ∞) (hneg : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P = ∞) :
    ∫⁻ ω in {ω | strictAscTime X 1 ω < ⊤}, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P = ∞ ∧
      ∫⁻ ω in {ω | strictDescTime X 1 ω < ⊤},
        ENNReal.ofReal (-stoppedValue X (strictDescTime X 1) ω) ∂P = ∞ := by
  exact Kallenberg.Internal.RandomWalk.setLIntegral_ladderHeight_eq_top hX hpos hneg

end Fluctuations

end Kallenberg

