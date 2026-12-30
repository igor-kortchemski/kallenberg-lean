/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Lebesgue measure on the half-line

Total mass and finiteness on bounded sets of `lebesgueNNReal`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg.Internal.JumpProcess
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- Lebesgue measure on `ℝ≥0` is finite on bounded sets. -/
lemma isBoundedlyFinite_lebesgueNNReal : lebesgueNNReal.IsBoundedlyFinite := by
  refine ⟨fun B hB ↦ ?_⟩
  obtain ⟨b, hb⟩ := hB.bddAbove
  exact (measure_mono fun x hx ↦ hb hx).trans_lt
    ((Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic b).trans_lt ENNReal.coe_lt_top)

/-- Lebesgue measure on `ℝ≥0` has infinite total mass. -/
lemma lebesgueNNReal_univ : lebesgueNNReal Set.univ = ∞ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦
    (Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic r).ge.trans (measure_mono (Set.subset_univ _))

end Kallenberg.Internal.LevyProcesses
