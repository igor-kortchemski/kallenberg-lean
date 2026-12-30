/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.GeneratorDuality
public import Kallenberg.Internal.MalliavinCalculus.GaussianModels
public import Kallenberg.Internal.MalliavinCalculus.GaussianObstruction

/-! # Auxiliary results: Canonical line example

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GeneratorCalculus`.

The obstruction for a coordinate in a unit direction is specialized to the canonical isonormal
process `h ↦ (x ↦ h * x)` on the standard normal line, with `h = 1`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.MalliavinCalculus

/-- The standard normal space gives a counterexample for [kallenberg2021], Theorem 21.26, without
square integrability of the second derivative. For the isonormal process `ζ(h, x) = h x` with
measurable coordinates, the function `ξ(x) = ∫_0^x sin (e^{y²}) dy` is infinitely differentiable
with derivative bounded by `1`. It is a smooth cylinder variable outside the domain of `L`. -/
theorem exists_isSmoothCylinder_not_exists_hasOrnsteinUhlenbeckGenerator :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, Real.sin (Real.exp (y ^ 2))
    ∃ hζ : IsIsonormal ζ (gaussianReal 0 1), (∀ h, Measurable (ζ h)) ∧ ContDiff ℝ (⊤ : ℕ∞) ξ ∧
      (∀ x, ‖deriv ξ x‖ ≤ 1) ∧ IsSmoothCylinder ζ ξ ∧ ¬ ∃ η : ℝ → ℝ, HasOrnsteinUhlenbeckGenerator hζ ξ η := by
  intro ζ ξ
  have h := GaussianObstruction.unit GaussianModels.standard.1 (h := (1 : ℝ)) norm_one
  simp only [one_mul] at h
  exact ⟨GaussianModels.standard.1, GaussianModels.standard.2, GaussianObstruction.contDiff_primitive,
    GaussianObstruction.norm_deriv_primitive_le, h⟩

end Kallenberg.Internal.MalliavinCalculus
