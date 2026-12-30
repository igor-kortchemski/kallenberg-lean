/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Internal.ErgodicTheory.CompositionOperatorIterates

/-! # Birkhoff sums for measure preserving maps

[kallenberg2021], Chapter 25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksMeasurePreserving

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {θ : S → S}

/-- For the composition with a map `θ` that preserves `μ`, the sums `S_n f` are almost everywhere
the usual sums `∑_{k < n} f ∘ θ^k`, for all `n` together. Here `f` is an integrable function. The
theorems on operators then apply to `θ`, as in Chapter 25. -/
theorem ae_birkhoffSum_compMeasurePreserving_eq (hθ : MeasurePreserving θ μ μ) {f : S → ℝ} (hf : Integrable f μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ,
      (birkhoffSum (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap id n (hf.toL1 f) : Lp ℝ 1 μ) s
        = birkhoffSum θ f n s := by
  exact Kallenberg.Internal.ErgodicTheory.ae_birkhoffSum_compMeasurePreserving_eq hθ hf

end ChecksMeasurePreserving

end Kallenberg

