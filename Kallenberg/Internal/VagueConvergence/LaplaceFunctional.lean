/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization

/-! # The functional `μ ↦ e^{-μ f}` on the space of boundedly finite measures

For a test function `f`, this functional is bounded and continuous for the vague topology. -/

@[expose] public section

open MeasureTheory
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Kallenberg.Internal.VagueConvergence

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] {f : S → ℝ≥0}

/-- For a test function `f`, the functional `μ ↦ e^{-μ f}` on `𝓜_S`, as a bounded continuous
function for the vague topology. -/
noncomputable def laplaceFunctional (hf : IsVagueTestFunction f) : BoundedlyFiniteMeasure S →ᵇ ℝ :=
  ENNReal.expNegBCF.compContinuous ⟨_, continuous_lintegral_of_isVagueTestFunction hf⟩

/-- The value of `laplaceFunctional` at a measure `μ` is `e^{-μ f}`. -/
theorem laplaceFunctional_apply (hf : IsVagueTestFunction f) (μ : BoundedlyFiniteMeasure S) :
    laplaceFunctional hf μ = ENNReal.expNeg (∫⁻ s, f s ∂(μ : Measure S)) := rfl

end Kallenberg.Internal.VagueConvergence
