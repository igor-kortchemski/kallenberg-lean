/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Coordinate contraction of rates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A bilinear form at a point of the domain of local coordinates is the combination
`∑_{i,j} b(∂_i, ∂_j) dx^i ⊗ dx^j` of the coordinate tensors, as an equality of continuous bilinear
maps. -/
theorem ChartContraction.eq_sum_smul_tensorForm {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    b = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) •
      tensorForm I (fun y ↦ mvfderiv I (fun q ↦ z q i) y) (fun y ↦ mvfderiv I (fun q ↦ z q j) y) x := by
  ext u v
  rw [eq_sum_apply_coordVector z hx b u v]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rfl

/-- The derivative of a function that is differentiable at a point of the domain of local
coordinates, applied to a tangent vector `a`, is `∑_i dx^i(a) ∂_i f`. -/
theorem ChartContraction.mvfderiv_eq_sum_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) {f : S → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (a : TangentSpace I x) :
    mvfderiv I f x a = ∑ i, mvfderiv I (fun q ↦ z q i) x a * z.coordDeriv i f x := by
  conv_lhs => rw [CoordinateFrame.expand z hx a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, (mvfderiv_coordVector z hx i).2 f hf]

/-- [kallenberg2021], Theorem 35.15 (iii), the algebra behind the second formula: for a tangent
vector `a` and a tensor `c` at a point `x` of the domain of the coordinates `z`, with
`a^i = dz^i(a)` and `c^{ij} = ⟨c, dz^i ⊗ dz^j⟩`,
`½ ⟨c, ∇f⟩ + df(a) = ½ ∑ c^{ij} (∂²_{ij} f - ∑_k Γ^k_{ij} ∂_k f) + ∑ a^i ∂_i f`. -/
theorem LocalCoordinates_IsChristoffelSymbol_half_hessian_add_mvfderiv_eq [IsManifold I ∞ S]
    {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) (f : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source) (a : TangentSpace I x)
    (c : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    1 / 2 * c (D.hessian f x) + mvfderiv I f x a =
      1 / 2 * ∑ i, ∑ j, c (tensorForm I (fun y ↦ mvfderiv I (fun q ↦ z q i) y) (fun y ↦ mvfderiv I (fun q ↦ z q j) y) x) *
          (z.coordDeriv i (z.coordDeriv j f) x - ∑ k, Γ k i j x * z.coordDeriv k f x) +
        ∑ i, mvfderiv I (fun q ↦ z q i) x a * z.coordDeriv i f x := by
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := (f.contMDiff x).mdifferentiableAt (by simp)
  have hc : c (D.hessian f x) =
      ∑ i, ∑ j, c (tensorForm I (fun y ↦ mvfderiv I (fun q ↦ z q i) y) (fun y ↦ mvfderiv I (fun q ↦ z q j) y) x) *
        (z.coordDeriv i (z.coordDeriv j f) x - ∑ k, Γ k i j x * z.coordDeriv k f x) := by
    conv_lhs => rw [ChartContraction.eq_sum_smul_tensorForm z hx (D.hessian f x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, hΓ.apply_coordVector f x hx i j, mul_comm]
  rw [hc, ChartContraction.mvfderiv_eq_sum_coordDeriv z hx hf a]

end Kallenberg.Internal.StochasticGeometry
