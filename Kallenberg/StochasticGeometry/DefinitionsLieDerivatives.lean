/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.MetricGeodesics

/-! # Definitions: local flows and Lie derivatives of forms

[kallenberg2021], A7.4. -/

@[expose] public section

open Filter Manifold MeasureTheory
open scoped Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: local flows, Lie derivatives of forms -/

namespace Manifold

section LieDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The map `F`, written `F t y`, is a flow of the vector field `u` near the point `x`, for short
times: at all points `(t, y)` close to `(0, x)` it is smooth in `(t, y)`, `F 0 y = y`, and the curve
`t ↦ F t y` has the velocity `u (F t y)`. The other values of `F` are arbitrary. A smooth vector
field on a finite-dimensional smooth manifold without boundary has such a map near every point, see
`Kallenberg.exists_isLocalFlowAt`. -/
def IsLocalFlowAt (u : ∀ y : S, TangentSpace I y) (x : S) (F : ℝ → S → S) : Prop :=
  ∀ᶠ p : ℝ × S in 𝓝 (0, x), ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × S ↦ F q.1 q.2) p ∧ F 0 p.2 = p.2 ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t ↦ F t p.2) p.1 ((1 : ℝ →L[ℝ] ℝ).smulRight (u (F p.1 p.2)))

/-- The form `β` is the Lie derivative `𝓛_u α` of the form `α` along the vector field `u`: for every
point `x` and every local flow `F` of `u` near `x`, the pull-back of `α` by `F t` at `x` has the
derivative `β x` at `t = 0`. At a point where `u` has no such flow, this places no condition on
`β x`. For smooth `u` and `α` on a finite-dimensional Hausdorff smooth manifold without boundary,
this characterizes the usual Lie derivative, which [kallenberg2021], Theorem A7.4, does not recall;
see `Kallenberg.exists_isLieDerivativeOneForm_and_iff`. -/
def IsLieDerivativeOneForm (u : ∀ x : S, TangentSpace I x) (α β : ∀ x : S, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : S) (F : ℝ → S → S), IsLocalFlowAt u x F → HasDerivAt (fun t ↦ pullbackOneForm I I (F t) α x) (β x) 0

/-- The bilinear form `β` is the Lie derivative `𝓛_u b` of the bilinear form `b` along the vector
field `u`: for every point `x` and every local flow `F` of `u` near `x`, the pull-back of `b` by
`F t` at `x` has the derivative `β x` at `t = 0`. At a point where `u` has no such flow, this places
no condition on `β x`. For smooth `u` and `b` on a finite-dimensional Hausdorff smooth manifold
without boundary, this characterizes the usual Lie derivative. The number
`lieDerivativeBilinearForm u b v w x` is defined by formula (iv) of [kallenberg2021], Theorem A7.4;
that both agree is `Kallenberg.exists_isLieDerivativeBilinearForm_and_iff`. -/
def IsLieDerivativeBilinearForm (u : ∀ x : S, TangentSpace I x) (b β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ (x : S) (F : ℝ → S → S), IsLocalFlowAt u x F → HasDerivAt (fun t ↦ pullbackBilinearForm I I (F t) b x) (β x) 0

end LieDerivatives

end Manifold
