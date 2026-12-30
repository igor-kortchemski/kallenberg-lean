/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.MaximalAverageTailBound
public import Kallenberg.Internal.ErgodicTheory.MaximalAverageMomentBounds

/-! # Maximal inequalities for stationary sequences

[kallenberg2021], 25.10, 25.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 25.10 and 25.11: maximum inequalities -/

section Maximum

/-- [kallenberg2021], Proposition 25.10 (i): for every `p > 1` there is a constant `C` with
`E |M|^p ≤ C E |ξ_1|^p`, for every stationary sequence of real variables, where `M = sup_n S_n / n`
in `(-∞, ∞]`. The constant depends on `p` only. Both sides may be infinite. -/
theorem exists_lintegral_supAverage_rpow_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {Ω : Type u} {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ},
      IsStationaryProcess ξ P → ∫⁻ ω, (supAverage ξ ω).abs ^ p ∂P ≤ C * ∫⁻ ω, ‖ξ 0 ω‖ₑ ^ p ∂P := by
  exact Kallenberg.Internal.ErgodicTheory.exists_lintegral_supAverage_rpow_le hp

/-- [kallenberg2021], Proposition 25.10 (ii): for every real `r ≥ 0` there is a constant `C` with
`E(|M| log₊^r |M|) ≤ C (1 + E(|ξ_1| log₊^{r+1} |ξ_1|))`, for every stationary sequence of real
variables. The constant depends on `r` only. For `r = 0` the left side is `E |M|`. -/
theorem exists_lintegral_mulLogPow_supAverage_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ≥0, ∀ {Ω : Type u} {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ},
      IsStationaryProcess ξ P → ∫⁻ ω, ENNReal.mulLogPow r (supAverage ξ ω).abs ∂P ≤
        C * (1 + ∫⁻ ω, ENNReal.mulLogPow (r + 1) ‖ξ 0 ω‖ₑ ∂P) := by
  exact Kallenberg.Internal.ErgodicTheory.exists_lintegral_mulLogPow_supAverage_le hr

/-- [kallenberg2021], Lemma 25.11: `r P {sup_n S_n / n > 2 r} ≤ E(ξ_1 ; ξ_1 > r)` for a stationary
sequence. The book assumes that the variables are integrable and that `r > 0`. Neither is needed
here, since the right side is an integral with values in `[0, ∞]`. -/
theorem mul_measure_supAverage_gt_le_setLIntegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ}
    (hξ : IsStationaryProcess ξ P) (r : ℝ≥0) :
    r * P {ω | ((2 * r : ℝ) : EReal) < supAverage ξ ω} ≤ ∫⁻ ω in {ω | (r : ℝ) < ξ 0 ω}, ENNReal.ofReal (ξ 0 ω) ∂P := by
  exact Kallenberg.Internal.ErgodicTheory.mul_measure_supAverage_gt_le_setLIntegral hξ r

end Maximum

end Kallenberg

