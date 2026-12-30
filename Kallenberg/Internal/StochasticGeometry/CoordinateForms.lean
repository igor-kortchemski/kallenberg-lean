/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DefinitionsLieDerivatives

/-! # Auxiliary results: Forms in local coordinates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.VectorFieldsAndForms`. -/

@[expose] public section

open Manifold
open scoped Manifold

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- [kallenberg2021], Lemma A7.3 (i): `f dg = ∑ i, f (∂_i g) dz^i` on the domain of the local
coordinates `z`. The function `f` is arbitrary, and `g` need only be differentiable at the point. -/
theorem smul_mvfderiv_eq_sum_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (f : S → ℝ) {g : S → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    f x • mvfderiv I g x = ∑ i, (f x * z.coordDeriv i g x) • mvfderiv I (fun y ↦ z y i) x := by
  ext u
  have hg' : mvfderiv I g x u = ∑ i, mvfderiv I (fun y ↦ z y i) x u * z.coordDeriv i g x := by
    conv_lhs => rw [CoordinateFrame.expand z hx u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, (mvfderiv_coordVector z hx i).2 g hg]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [hg', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- [kallenberg2021], Lemma A7.3 (ii): `f (dg ⊗ dh) = ∑ i, ∑ j, f (∂_i g) (∂_j h) (dz^i ⊗ dz^j)` on
the domain of the local coordinates `z`. The function `f` is arbitrary, and `g` and `h` need only be
differentiable at the point. -/
theorem smul_tensorForm_mvfderiv_eq_sum_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (f : S → ℝ) {g h : S → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    f x • tensorForm I (fun y ↦ mvfderiv I g y) (fun y ↦ mvfderiv I h y) x =
      ∑ i, ∑ j, (f x * z.coordDeriv i g x * z.coordDeriv j h x) •
        tensorForm I (fun y ↦ mvfderiv I (fun w ↦ z w i) y) (fun y ↦ mvfderiv I (fun w ↦ z w j) y) x := by
  ext u v
  rw [eq_sum_apply_coordVector z hx
    (f x • tensorForm I (fun y ↦ mvfderiv I g y) (fun y ↦ mvfderiv I h y) x) u v]
  simp only [sum_apply, smul_apply, smul_eq_mul, tensorForm, ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(mvfderiv_coordVector z hx i).2 g hg, (mvfderiv_coordVector z hx j).2 h hh]
  ring

end Kallenberg.Internal.StochasticGeometry
