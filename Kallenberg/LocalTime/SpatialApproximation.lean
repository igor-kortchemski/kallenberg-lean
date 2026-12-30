/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.OccupationLocalTimeApproximation

/-! # Local time as a limit of occupation measures

[kallenberg2021], 29.6. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 29.2: the reflection lemma of Skorohod -/

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### 29.6: approximation of the local time by occupation measures -/

/-- [kallenberg2021], Corollary 29.6: outside one null set, `L_t^x = lim h⁻¹ η_t [x, x + h)` as
`h > 0` tends to `0`, for all `x` and `t`. The convergence is moreover uniform for `t` in bounded
intervals; the book states it for each `t`. For `h < 0` see
`ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_iff_eq_zero`. The measures `η_t` are finite. -/
theorem ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h)))
        (fun t ↦ L x t ω) (𝓝[>] 0) (Set.Iic T) := by
  exact Kallenberg.Internal.LocalTime.ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_nhdsGT h𝓕 hL hQ

/-- Complement to [kallenberg2021], Corollary 29.6: the intervals to the left of `x` give the left
limit `L_t^{x-}`, and the symmetric intervals give the mean of `L_t^x` and `L_t^{x-}`, outside one
null set, uniformly for `t` in bounded intervals. -/
theorem ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_and_Ioo_nhdsGT (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (T : ℝ≥0),
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico (x - h) x))
        (fun t ↦ Function.leftLim (fun y ↦ L y t ω) x) (𝓝[>] 0) (Set.Iic T) ∧
      TendstoUniformlyOn (fun (h : ℝ) (t : ℝ≥0) ↦ (2 * h)⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ioo (x - h) (x + h)))
        (fun t ↦ (L x t ω + Function.leftLim (fun y ↦ L y t ω) x) / 2) (𝓝[>] 0) (Set.Iic T) := by
  exact Kallenberg.Internal.LocalTime.ae_tendstoUniformlyOn_clockOccupationMeasure_Ico_and_Ioo_nhdsGT h𝓕 hL hQ

/-- [kallenberg2021], Corollary 29.6, read with `h` of both signs, fails wherever the local time is
not `0`: for `h < 0` the interval `[x, x + h)` is empty. By
`integrable_and_integral_isSemimartingaleLocalTime_of_isBrownianReal` this happens with positive
probability for Brownian motion, `x = 0` and `t = 1`. -/
theorem ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_iff_eq_zero (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hL : IsSemimartingaleLocalTimeField 𝓕 P X L) (hQ : IsSemimartingaleCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0),
      Tendsto (fun h : ℝ ↦ h⁻¹ * (clockOccupationMeasure X Q t ω).real (Set.Ico x (x + h))) (𝓝[≠] 0) (𝓝 (L x t ω)) ↔
        L x t ω = 0 := by
  exact Kallenberg.Internal.LocalTime.ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_iff_eq_zero h𝓕 hL hQ

/-- [kallenberg2021], Corollary 29.6, the reading with `h` of both signs does not hold: for an
`𝓕`-Brownian motion, `x = 0` and `t = 1`, it is not almost surely true that `h⁻¹ η_t [x, x + h)`
tends to `L_t^x` as `h ≠ 0` tends to `0`. -/
theorem not_ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_of_isBrownianReal (h𝓕 : 𝓕.IsCompleteFor P) {B Q : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (hL : IsSemimartingaleLocalTimeField 𝓕 P B L)
    (hQ : IsSemimartingaleCovariation 𝓕 P B B Q) :
    ¬ ∀ᵐ ω ∂P, Tendsto (fun h : ℝ ↦ h⁻¹ * (clockOccupationMeasure B Q 1 ω).real (Set.Ico 0 (0 + h))) (𝓝[≠] 0)
      (𝓝 (L 0 1 ω)) := by
  exact Kallenberg.Internal.LocalTime.not_ae_tendsto_clockOccupationMeasure_Ico_nhdsNE_of_isBrownianReal h𝓕 hB hB𝓕 hL hQ

end Stochastic

end Kallenberg

