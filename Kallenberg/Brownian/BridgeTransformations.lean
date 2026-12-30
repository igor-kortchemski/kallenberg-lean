/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.Internal.Supplements.BrownianBridge

/-! # Brownian bridge transformations

[kallenberg2021], 14.6.

The finite-dimensional characterizations do not assume path continuity. The bridge transformations
include the endpoints 0 and 1. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- [kallenberg2021], after Theorem 14.5: the covariance function of a Brownian bridge, in the form
`s (1 - t)` for `s ≤ t`. -/
theorem covariance_bridge_eq_mul_one_sub {X : I → Ω → ℝ} (hX : IsPreBrownianBridgeReal X P) {s t : I}
    (hst : s ≤ t) : cov[X s, X t; P] = s * (1 - t) := by
  exact Kallenberg.Internal.Supplements.covariance_bridge_eq_mul_one_sub hX hst

/-- [kallenberg2021], after Theorem 14.5: if `W` has the finite-dimensional laws of a Brownian
motion, then `W t - t W 1`, `t ∈ [0, 1]`, is a pre-Brownian bridge. No path is assumed continuous.
-/
theorem isPreBrownianBridgeReal_sub_mul {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) :
    IsPreBrownianBridgeReal (fun (t : I) ω ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P := by
  exact Kallenberg.Internal.Supplements.isPreBrownianBridgeReal_sub_mul hW

/-- [kallenberg2021], after Theorem 14.5: if `W` is a Brownian motion, then `W t - t W 1`,
`t ∈ [0, 1]`, is a Brownian bridge. -/
theorem isBrownianBridgeReal_sub_mul {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    IsBrownianBridgeReal (fun (t : I) ω ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P := by
  exact Kallenberg.Internal.Supplements.isBrownianBridgeReal_sub_mul hW

/-- [kallenberg2021], after Theorem 14.5: let `W` be any Brownian motion, possibly on another
probability space. A process `X` on `[0, 1]` is a pre-Brownian bridge iff, for every finite set of
times, the values of `X` at these times have the joint law of those of `W t - t W 1`. Only the
finite-dimensional laws of `W` matter. -/
theorem isPreBrownianBridgeReal_iff_forall_finset_identDistrib {X : I → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsPreBrownianReal W P') :
    IsPreBrownianBridgeReal X P ↔
      ∀ J : Finset I, IdentDistrib (fun ω (t : J) ↦ X t ω)
        (fun ω (t : J) ↦ W (unitInterval.toNNReal t) ω - (t : I) * W 1 ω) P P' := by
  exact Kallenberg.Internal.Supplements.isPreBrownianBridgeReal_iff_forall_finset_identDistrib hW

/-- [kallenberg2021], after Theorem 14.5: the same characterization by the law of the whole process,
on the product space `[0, 1] → ℝ` with the product σ-field. Here all the variables are measurable,
as in the book, so that the two laws are well defined. -/
theorem isPreBrownianBridgeReal_iff_identDistrib {X : I → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    {W : ℝ≥0 → Ω' → ℝ} (hWm : ∀ t, Measurable (W t)) (hW : IsPreBrownianReal W P') :
    IsPreBrownianBridgeReal X P ↔
      IdentDistrib (fun ω (t : I) ↦ X t ω)
        (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P P' := by
  exact Kallenberg.Internal.Supplements.isPreBrownianBridgeReal_iff_identDistrib hXm hWm hW

/-- [kallenberg2021], after Theorem 14.5: let `W` be any Brownian motion, possibly on another
probability space. A process on `[0, 1]` is a Brownian bridge iff almost every path is continuous
and the process has the law of `W t - t W 1`, for the product σ-field. No measurability is assumed:
each side of the equivalence, and the hypothesis on `W`, contain what is needed. -/
theorem isBrownianBridgeReal_iff_identDistrib {X : I → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsBrownianReal W P') :
    IsBrownianBridgeReal X P ↔
      (∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) ∧
        IdentDistrib (fun ω (t : I) ↦ X t ω)
          (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P P' := by
  exact Kallenberg.Internal.Supplements.isBrownianBridgeReal_iff_identDistrib hW

/-- Check of `divOneAdd` and `oneDivOneAdd`: their values as real numbers, and the relation
`1 - t / (1 + t) = 1 / (1 + t)`. -/
theorem coe_divOneAdd_and_coe_oneDivOneAdd (t : ℝ≥0) :
    (unitInterval.divOneAdd t : ℝ) = t / (1 + t) ∧
      (unitInterval.oneDivOneAdd t : ℝ) = 1 / (1 + t) ∧
      unitInterval.symm (unitInterval.divOneAdd t) = unitInterval.oneDivOneAdd t := by
  exact Kallenberg.Internal.Supplements.coe_divOneAdd_and_coe_oneDivOneAdd t

end Checks

/-! ### 14.6: the transformations between Brownian motion and bridge -/

section Transformations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 14.6 (i), second assertion: if `B` is a Brownian motion, then the
processes `(1 - t) B (t / (1 - t))` and `t B ((1 - t) / t)`, `t ∈ (0, 1)`, are Brownian bridges once
they are given the value `0` at `t = 0` and at `t = 1`. In particular they tend to `0` almost surely
at both endpoints. The first assertion, on `t B (1 / t)`, is `Kallenberg.isBrownianReal_inversion`.
-/
theorem isBrownianBridgeReal_of_isBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianBridgeReal (fun (t : I) ω ↦ if t = 0 ∨ t = 1 then 0 else
        (1 - (t : ℝ)) *
          B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω) P ∧
      IsBrownianBridgeReal (fun (t : I) ω ↦ if t = 0 ∨ t = 1 then 0 else
        (t : ℝ) *
          B (unitInterval.toNNReal (unitInterval.symm t) / unitInterval.toNNReal t) ω) P := by
  exact Kallenberg.Internal.Supplements.isBrownianBridgeReal_of_isBrownianReal hB

/-- [kallenberg2021], Lemma 14.6 (ii), first assertion: if `X` is a Brownian bridge, then so is
`X (1 - t)`. -/
theorem isBrownianBridgeReal_symm {X : I → Ω → ℝ} (hX : IsBrownianBridgeReal X P) :
    IsBrownianBridgeReal (fun t ω ↦ X (unitInterval.symm t) ω) P := by
  exact Kallenberg.Internal.Supplements.isBrownianBridgeReal_symm hX

/-- [kallenberg2021], Lemma 14.6 (ii), second assertion: if `X` is a Brownian bridge, then
`(1 + t) X (t / (1 + t))` and `(1 + t) X (1 / (1 + t))`, `t ≥ 0`, are Brownian motions. -/
theorem isBrownianReal_of_isBrownianBridgeReal {X : I → Ω → ℝ} (hX : IsBrownianBridgeReal X P) :
    IsBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.divOneAdd t) ω) P ∧
      IsBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.oneDivOneAdd t) ω) P := by
  exact Kallenberg.Internal.Supplements.isBrownianReal_of_isBrownianBridgeReal hX

/-- [kallenberg2021], Lemma 14.6 (ii), first assertion, for the finite-dimensional laws alone: if
`X` is a pre-Brownian bridge, then so is `X (1 - t)`. No path is assumed continuous. -/
theorem isPreBrownianBridgeReal_symm {X : I → Ω → ℝ} (hX : IsPreBrownianBridgeReal X P) :
    IsPreBrownianBridgeReal (fun t ω ↦ X (unitInterval.symm t) ω) P := by
  exact Kallenberg.Internal.Supplements.isPreBrownianBridgeReal_symm hX

/-- [kallenberg2021], Lemma 14.6 (ii), second assertion, for the finite-dimensional laws alone: if
`X` is a pre-Brownian bridge, then `(1 + t) X (t / (1 + t))` and `(1 + t) X (1 / (1 + t))`, `t ≥ 0`,
have the finite-dimensional laws of a Brownian motion. No path is assumed continuous. -/
theorem isPreBrownianReal_of_isPreBrownianBridgeReal {X : I → Ω → ℝ}
    (hX : IsPreBrownianBridgeReal X P) :
    IsPreBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.divOneAdd t) ω) P ∧
      IsPreBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.oneDivOneAdd t) ω) P := by
  exact Kallenberg.Internal.Supplements.isPreBrownianReal_of_isPreBrownianBridgeReal hX

end Transformations

end Kallenberg

