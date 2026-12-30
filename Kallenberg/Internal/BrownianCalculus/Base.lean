/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian

/-! # Brownian motion through stochastic calculus: shared lemmas

Shared path and terminal-value lemmas. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-- For a nondecreasing process, its terminal value is the supremum over the natural times. -/
lemma terminalValue_eq_iSup_nat_of_monotone {Ω : Type*} {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ A t ω) (ω : Ω) :
    terminalValue A ω = ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
  unfold terminalValue
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (hmono ω hn.le))
  · refine iSup_le fun n => ?_
    exact le_iSup_of_le (n : ℝ≥0) le_rfl

end Kallenberg.Internal.BrownianCalculus
