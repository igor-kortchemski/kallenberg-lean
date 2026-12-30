/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.BrownianRange
public import Kallenberg.Internal.LocalTime.RangeSupport

/-! # Local time and the range of a continuous local martingale

[kallenberg2021], 29.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg

/-! ### 29.18: range and support -/

section RangeSupport

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 29.18: let `M` be a continuous local martingale with local time `L`,
in the version that is regular in the level. Then outside one null set, for all levels `x` and all
times `t` together, `L_t^x > 0` iff `inf_{s ≤ t} M_s < x < sup_{s ≤ t} M_s`. The inequalities are
strict: at the extreme values of `M` on `[0, t]` the local time is `0`. If `M` is constant on
`[0, t]`, both conditions fail for every `x`. The initial value is arbitrary. -/
theorem ae_localTime_pos_iff_iInf_lt_and_lt_maxProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} {L : ℝ → ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hL : IsSemimartingaleLocalTimeField 𝓕 P M L) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), 0 < L x t ω ↔ (⨅ s : Set.Iic t, M s ω) < x ∧ x < maxProcess M t ω := by
  exact Kallenberg.Internal.LocalTime.ae_localTime_pos_iff_iInf_lt_and_lt_maxProcess h𝓕 hM hL

end RangeSupport

end Kallenberg

