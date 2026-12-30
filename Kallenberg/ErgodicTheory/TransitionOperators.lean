/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators
public import Kallenberg.Internal.ErgodicTheory.InvariantKernelLpContractions

/-! # Transition operators on `L^p`

[kallenberg2021], 26.1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksKernel

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 26.1: a measure `ν` is invariant for the kernel `κ` if and only
if `ν(T f) = ν f` for every measurable `f ≥ 0`, where `T` is the transition operator. The measure
and the kernel are arbitrary. -/
theorem invariant_iff_lintegral_transitionOpENNReal {κ : Kernel S S} {ν : Measure S} :
    κ.Invariant ν ↔ ∀ f : S → ℝ≥0∞, Measurable f → ∫⁻ x, κ.transitionOpENNReal f x ∂ν = ∫⁻ x, f x ∂ν := by
  exact Kallenberg.Internal.ErgodicTheory.invariant_iff_lintegral_transitionOpENNReal

end ChecksKernel

/-! ### Transition and contraction operators, 26.1 -/

section Transition

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {ν : Measure S}

/-- [kallenberg2021], Lemma 26.1 (i), for functions: if `ν` is invariant for the probability kernel
`κ`, the transition operator satisfies `‖T f‖_p ≤ ‖f‖_p` in `L^p(ν)`, for every `p` in `[1, ∞]`. The
measure `ν` can be infinite, and need not be σ-finite. The right-hand side is `∞` if `f` is not in
`L^p`. Measurability is needed: the integral of a function that is not measurable has no meaning
here. -/
theorem eLpNorm_transitionOp_le (hν : κ.Invariant ν) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : S → ℝ} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (κ.transitionOp f) p ν ≤ eLpNorm f p ν := by
  exact Kallenberg.Internal.ErgodicTheory.eLpNorm_transitionOp_le hν hp hf

end Transition

end Kallenberg

