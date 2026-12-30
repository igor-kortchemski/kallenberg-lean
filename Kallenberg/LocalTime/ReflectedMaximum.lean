/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.SignIntegral

/-! # The maximum of a Brownian motion and its local time

[kallenberg2021], 29.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 29.3: local time and maximum process -/

section MaximumProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 29.3 (Lévy): let `L` be the local time at `0` of an `𝓕`-Brownian
motion `B`, and `M_t = sup_{s ≤ t} B_s`. Then the processes `(L, |B|)` and `(M, M - B)` have the
same law, as random elements of the space of all paths `ℝ≥0 → ℝ × ℝ`. The processes are those of one
and the same Brownian motion. -/
theorem identDistrib_localTime_abs_maxProcess_sub (h𝓕 : 𝓕.IsCompleteFor P) {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ (L t ω, |B t ω|)) (fun ω (t : ℝ≥0) ↦ (maxProcess B t ω, maxProcess B t ω - B t ω)) P P := by
  exact Kallenberg.Internal.LocalTime.identDistrib_localTime_abs_maxProcess_sub h𝓕 hB hB𝓕 hL

end MaximumProcess

end Kallenberg

