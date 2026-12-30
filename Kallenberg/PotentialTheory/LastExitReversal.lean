/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.ForwardPrefix
public import Kallenberg.Internal.PotentialTheory.SegmentFlip
public import Kallenberg.Internal.PotentialTheory.ShiftWindow
public import Kallenberg.Internal.PotentialTheory.StoppedLaws
public import Kallenberg.Internal.PotentialTheory.SurvivingLaws

/-! # Time reversal at the last exit

[kallenberg2021], 34.18. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: hitting and quitting during the successive excursions in a smaller domain -/

namespace Kallenberg

section Green

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.18: time reversal -/

/-- [kallenberg2021], Theorem 34.18: let `K` be a compact subset of the Greenian open set `D`, with
regular boundary, `γ = γ_K^D` the last exit time and `μ = μ_K^D` the equilibrium measure. Under
`P_μ = ∫ P_x μ(dx)`, which is not normalized, the stopped process `t ↦ X_{γ ∧ t}` and the reversed
one `t ↦ X_{(γ - t)₊}` have the same law. The laws are measures on the product space; both maps take
their values in the continuous paths, and the equality determines their laws on the space of
continuous paths. The subtraction is that of `ℝ≥0`. On the event `γ = ∞`, of measure `0`, `γ` is
replaced by `0`. -/
theorem map_stopped_lastExitTime_eq_map_reversed (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) :
    ((equilibriumMeasure Q D K).bind Q).map (fun ω (t : ℝ≥0) ↦ ω.1 (min ((lastExitTime D K ω).untopD 0) t)) =
      ((equilibriumMeasure Q D K).bind Q).map fun ω (t : ℝ≥0) ↦ ω.1 ((lastExitTime D K ω).untopD 0 - t) := by
  exact Kallenberg.Internal.PotentialTheory.map_stopped_lastExitTime_eq_map_reversed hQ hD hG hK

/-! ### Checks of the definitions: excursions in a smaller domain -/

variable {D' : Set (EuclideanSpace ℝ (Fin d))}

end Green

end Kallenberg
