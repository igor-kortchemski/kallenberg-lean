/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # Processes stopped at deterministic times -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Stopping at a deterministic time evaluates the process at the minimum of the two times. -/
theorem stoppedProcess_const_apply (X : ℝ≥0 → Ω → ℝ) (c t : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ : Ω => (c : WithTop ℝ≥0)) t ω = X (min t c) ω := by
  simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]

end Kallenberg.Internal.BrownianCalculus
