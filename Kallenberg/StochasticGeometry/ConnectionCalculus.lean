/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.ChartExistence
public import Kallenberg.Internal.StochasticGeometry.ChristoffelForm
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FlatSymbols
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.HessianChain
public import Kallenberg.Internal.StochasticGeometry.SmoothFactor
public import Kallenberg.Internal.StochasticGeometry.SymbolCriterion
public import Kallenberg.StochasticGeometry.ManifoldFoundations

/-! # Coordinate frames, the chain rule and Christoffel symbols

[kallenberg2021], 35.5, 35.6. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: assignments of versions to all forms -/

namespace Kallenberg

/-! ### Checks: local coordinates, Christoffel symbols -/

section ChecksCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Check of `LocalCoordinates`: in a manifold without boundary there are local coordinates near
every point, and their number is the dimension. -/
theorem exists_localCoordinates_mem_source [BoundarylessManifold I S] (x : S) :
    (∃ z : LocalCoordinates I S (Module.finrank ℝ E), x ∈ z.source) ∧
      ∀ (n : ℕ) (z : LocalCoordinates I S n), x ∈ z.source → n = Module.finrank ℝ E := by
  exact Kallenberg.Internal.StochasticGeometry.exists_localCoordinates_mem_source x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Check of `LocalCoordinates.coordVector` and `LocalCoordinates.coordDeriv`: `dx^k(∂_i)` is `1` if
`i = k` and `0` otherwise, and `∂_i f = df(∂_i)` for a function `f` that is differentiable at `x`.
-/
theorem mvfderiv_coordVector {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (i : Fin n) :
    (∀ k, mvfderiv I (fun y ↦ z y k) x (z.coordVector i x) = if i = k then 1 else 0) ∧
      ∀ f : S → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) f x → mvfderiv I f x (z.coordVector i x) = z.coordDeriv i f x := by
  exact Kallenberg.Internal.StochasticGeometry.mvfderiv_coordVector z hx i

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Check of `LocalCoordinates.coordVector`: a bilinear form is `∑_{i,j} b_{ij} dx^i ⊗ dx^j`, with
`b_{ij} = b(∂_i, ∂_j)`. -/
theorem eq_sum_apply_coordVector {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (u v : TangentSpace I x) :
    b u v = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) * (mvfderiv I (fun y ↦ z y i) x u * mvfderiv I (fun y ↦ z y j) x v) := by
  exact Kallenberg.Internal.StochasticGeometry.eq_sum_apply_coordVector z hx b u v

/-- Check of the Cartesian coordinates: they are defined everywhere, also for `n = 0`. -/
@[simp] theorem LocalCoordinates.source_cartesian (n : ℕ) : (LocalCoordinates.cartesian n).source = Set.univ := rfl

/-- Check of the Cartesian coordinates: `∂_i` is the unit vector `i`, and `∂_i f` is the partial
derivative of the library. -/
theorem cartesian_coordVector_and_coordDeriv {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (LocalCoordinates.cartesian n).source = Set.univ ∧ (LocalCoordinates.cartesian n).coordVector i x = (Pi.single i (1 : ℝ) : Fin n → ℝ) ∧
      ∀ f : (Fin n → ℝ) → ℝ, (LocalCoordinates.cartesian n).coordDeriv i f x = partialDeriv i f x := by
  exact Kallenberg.Internal.StochasticGeometry.cartesian_coordVector_and_coordDeriv i x

/-- [kallenberg2021], formula (7) of Chapter 35, and a check of
`LocalCoordinates.IsChristoffelSymbol`: on the domain of the coordinates `Γ^k_{ij} = -(∇x^k)_{ij}`.
So the Christoffel symbols are unique there. The coordinate `x^k` is only defined on the domain, and
`∇x^k` at `x` is computed with a smooth function `g` on `S` that agrees with it near `x`; there is
such a function. -/
theorem LocalCoordinates.IsChristoffelSymbol.eq_neg_hessian [T2Space S] {n : ℕ} {z : LocalCoordinates I S n}
    {D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S} {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D Γ) {x : S} (hx : x ∈ z.source)
    (k : Fin n) :
    (∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, g y = z y k) ∧ ∀ g : C^∞⟮I, S; ℝ⟯, (∀ᶠ y in 𝓝 x, g y = z y k) →
      ∀ i j, Γ k i j x = -D g x (z.coordVector i x) (z.coordVector j x) := by
  exact Kallenberg.Internal.StochasticGeometry.LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian hΓ hx k

/-- [kallenberg2021], after Theorem 35.6, and a check of `LocalCoordinates.IsChristoffelSymbol`: the
Christoffel symbols of the flat connection of `ℝ^n` in Cartesian coordinates are `0`. -/
theorem isChristoffelSymbol_flatConnection_zero (n : ℕ) :
    (LocalCoordinates.cartesian n).IsChristoffelSymbol (flatConnection (Fin n → ℝ)).hessian 0 := by
  exact Kallenberg.Internal.StochasticGeometry.isChristoffelSymbol_flatConnection_zero n

/-- Check of `HessianConnection.IsHessianOn`: for a function that is smooth on an open set `U` there
are such forms, and they are determined on `U`. If the function is smooth on `S`, the form `∇g` is
one of them. -/
theorem HessianConnection.exists_isHessianOn [T2Space S] (D : HessianConnection I S) {U : Set S} (hU : IsOpen U) {h : S → ℝ}
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    (∃ b, D.IsHessianOn h U b) ∧ (∀ b b', D.IsHessianOn h U b → D.IsHessianOn h U b' → ∀ x ∈ U, b x = b' x) ∧
      ∀ g : C^∞⟮I, S; ℝ⟯, D.IsHessianOn g U fun x ↦ D.hessian g x := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_exists_isHessianOn D hU hh

end ChecksCoordinates

/-! ### 35.5: the chain rule -/

section ChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], Theorem 35.5: the chain rule for a connection. For smooth functions
`f^1, …, f^n` on `S` and a smooth function `φ` on `ℝ^n`,
`∇(φ ∘ f) = ∑_i (∂_i φ ∘ f) ∇f^i + ∑_{i,j} (∂²_{ij} φ ∘ f) (df^i ⊗ df^j)`. The number `n` need not
be the dimension of `S`. No separation, dimension or boundary condition on `S` is needed. -/
theorem HessianConnection.hessian_smoothComp (D : HessianConnection I S) {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (f : Fin n → C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x) :
    D.hessian (smoothComp φ hφ f) x u v = ∑ i, partialDeriv i φ (fun k ↦ f k x) * D.hessian (f i) x u v +
      ∑ i, ∑ j, partialDeriv i (partialDeriv j φ) (fun k ↦ f k x) * (mvfderiv I (f i) x u * mvfderiv I (f j) x v) := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_hessian_smoothComp D hφ f x u v

end ChainRule

/-! ### 35.6: connections as differential operators -/

section DifferentialOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- [kallenberg2021], Theorem 35.6: let `D : f ↦ ∇f` be a linear map from the smooth functions to
the symmetric bilinear forms. These conditions are equivalent: (i) `D` satisfies
`∇f² = 2 f ∇f + 2 df ⊗ df`, so it is a connection; (ii) in all local coordinates `D` has Christoffel
symbols, that is, smooth functions `Γ^k_{ij} = Γ^k_{ji}` with
`(∇f)_{ij} = ∂²_{ij} f - ∑_k Γ^k_{ij} ∂_k f`; (iii) near every point there are some local
coordinates in which `D` has Christoffel symbols. The last two are the two readings of condition
(ii) of the book. The operator is not assumed to be local: this is a consequence of each condition.
-/
theorem hessian_mul_self_tfae_isChristoffelSymbol [BoundarylessManifold I S] (D : C^∞⟮I, S; ℝ⟯ →ₗ[ℝ] SmoothBilinearForm I S)
    (hD : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x), D f x u v = D f x v u) :
    List.TFAE [
      ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x),
        D (f * f) x u v = 2 * f x * D f x u v + 2 * (mvfderiv I f x u * mvfderiv I f x v),
      ∀ (n : ℕ) (z : LocalCoordinates I S n), ∃ Γ, z.IsChristoffelSymbol D Γ,
      ∀ x : S, ∃ (n : ℕ) (z : LocalCoordinates I S n), x ∈ z.source ∧ ∃ Γ, z.IsChristoffelSymbol D Γ] := by
  exact Kallenberg.Internal.StochasticGeometry.hessian_mul_self_tfae_isChristoffelSymbol D hD

/-- [kallenberg2021], Theorem 35.6, (i) ⇒ (ii), for a connection as in `HessianConnection`: it has
Christoffel symbols in all local coordinates. -/
theorem HessianConnection.exists_isChristoffelSymbol (D : HessianConnection I S) {n : ℕ} (z : LocalCoordinates I S n) :
    ∃ Γ, z.IsChristoffelSymbol D.hessian Γ := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_exists_isChristoffelSymbol D z

end DifferentialOperators

end Kallenberg
