/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.FellerPathChecks
public import Kallenberg.Internal.Feller.PathMeasurability

/-! # The canonical path space

[kallenberg2021], 17.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Checks of the definitions -/

section PathChecks

variable {S : Type*} [TopologicalSpace S]

/-- Check of `IsFellerPath`: constant paths are allowed, at `∞` too. A path which stays at `a ∈ S`
and is killed at time `r > 0` is allowed, and its terminal time is `r`. A path which comes back from
`∞` to `a` is not allowed. -/
theorem isFellerPath_examples [LocallyCompactSpace S] [T2Space S] (a : S) {r : ℝ≥0} (hr : 0 < r) :
    (∀ z : OnePoint S, IsFellerPath fun _ ↦ z) ∧
      IsFellerPath (fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty) ∧
      terminalTime (fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty) = r ∧
      ¬ IsFellerPath (fun t ↦ if t < r then OnePoint.infty else (a : OnePoint S)) := by
  exact Kallenberg.Internal.Feller.isFellerPath_examples a hr

/-- [kallenberg2021], before Theorem 17.17: `X ≡ ∞` on `[ζ, ∞)`, and before `ζ` neither `X_t` nor
`X_{t-}` is `∞`. -/
theorem eq_infty_iff_terminalTime_le [LocallyCompactSpace S] [T2Space S] (x : FellerPath S) (t : ℝ≥0) :
    (x.1 t = OnePoint.infty ↔ terminalTime x.1 ≤ t) ∧
      ((t : WithTop ℝ≥0) < terminalTime x.1 → Function.leftLim x.1 t ≠ OnePoint.infty) := by
  exact Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le x t

/-- The shift of the canonical space is the shift of paths. -/
theorem fellerShift_apply [T2Space (OnePoint S)] (x : FellerPath S) (s t : ℝ≥0) : (x.shift s).1 t = x.1 (t + s) := by
  exact Kallenberg.Internal.Feller.fellerShift_apply x s t

variable [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- [kallenberg2021], before Theorem 17.17: the events of `𝓕_∞ = ⨆ t, 𝓕 t` are all events of the
canonical space, and `ζ` is an optional time. -/
theorem iSup_fellerFiltration_and_isStoppingTime_terminalTime :
    ⨆ t, fellerFiltration S t = (inferInstance : MeasurableSpace (FellerPath S)) ∧
      IsStoppingTime (fellerFiltration S) fun x ↦ terminalTime x.1 := by
  exact Kallenberg.Internal.Feller.iSup_fellerFiltration_and_isStoppingTime_terminalTime

/-- The evaluation `X_s` and the shift `θ_s` are measurable in the pair of the time and the path. -/
theorem measurable_eval_and_fellerShift :
    (Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.1 p.1) ∧ Measurable fun p : ℝ≥0 × FellerPath S ↦ p.2.shift p.1 := by
  exact Kallenberg.Internal.Feller.measurable_eval_and_fellerShift

end PathChecks

end Kallenberg

