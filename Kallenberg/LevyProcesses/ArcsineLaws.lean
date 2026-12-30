/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.DiffuseTimes
public import Kallenberg.Internal.LevyProcesses.GridLaws
public import Kallenberg.Internal.LevyProcesses.PeakLocation
public import Kallenberg.Internal.LevyProcesses.PositiveDuration
public import Kallenberg.Internal.LevyProcesses.UniquePeak

/-! # Occupation and maximum times of symmetric Lévy processes

[kallenberg2021], 16.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.18: arcsine laws -/

section Arcsine

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- For the time `τ₁` in [kallenberg2021], Theorem 16.18, let `X` be a real Lévy process with almost
surely right-continuous paths with left limits. Suppose `-X_1` and `X_1` have the same law and
`X_1 ≠ 0` almost surely. Then the Lebesgue measure of the set of times `t ∈ [0, 1]` with `X_t > 0`
has the arcsine law. For a Lévy process, the symmetry of `X_1` is equivalent to `-X` and `X` having
the same law as processes. The condition `X_1 ≠ 0` almost surely excludes the zero process and the
compound Poisson processes. The functional is that of the Brownian case,
`hasLaw_volume_pos_arcsineLaw`. -/
theorem hasLaw_volume_pos_arcsineLaw_of_isLevyProcess (hX : IsLevyProcess X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hsymm : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) (hne : ∀ᵐ ω ∂P, X 1 ω ≠ 0) :
    HasLaw (fun ω ↦ volume.real {t : unitInterval | 0 < X (unitInterval.toNNReal t) ω}) arcsineLaw P := by
  exact Kallenberg.Internal.LevyProcesses.hasLaw_volume_pos_arcsineLaw_of_isLevyProcess hX hcadlag hsymm hne

/-- For the time `τ₂` in [kallenberg2021], Theorem 16.18, under the same conditions, the infimum of
the times `t ∈ [0, 1]` with `X_t ∨ X_{t-} = sup_{0 ≤ s ≤ 1} X_s` has the arcsine law. This is the
first time at which the supremum over `[0, 1]` is attained or approached from the left. Almost
surely there is such a time in `[0, 1]`. The left limit at `0` is `X_0`. For a continuous path this
is the functional of the Brownian case, `hasLaw_sInf_eq_maxProcess_arcsineLaw`. -/
theorem hasLaw_sInf_max_leftLim_eq_maxProcess_arcsineLaw (hX : IsLevyProcess X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hsymm : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) (hne : ∀ᵐ ω ∂P, X 1 ω ≠ 0) :
    HasLaw (fun ω ↦ ((sInf {t : ℝ≥0 | t ≤ 1 ∧ max (X t ω) (Function.leftLim (fun s ↦ X s ω) t) = maxProcess X 1 ω} : ℝ≥0) : ℝ))
      arcsineLaw P := by
  exact Kallenberg.Internal.LevyProcesses.hasLaw_sInf_max_leftLim_eq_maxProcess_arcsineLaw hX hcadlag hsymm hne

end Arcsine

end Kallenberg
