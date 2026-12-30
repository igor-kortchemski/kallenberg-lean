/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldFoundations
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks

/-! # Auxiliary results: Cartesian symbols

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- On `ℝ^n`, the flat connection applied to the `i`-th and `j`-th coordinate vectors is the second
partial derivative `∂²_{ij} f`. -/
theorem FlatSymbols.hessian_single {n : ℕ} (f : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    (x : Fin n → ℝ) (i j : Fin n) :
    (flatConnection (Fin n → ℝ)).hessian f x (Pi.single i (1 : ℝ) : Fin n → ℝ)
      (Pi.single j (1 : ℝ) : Fin n → ℝ) = partialDeriv i (partialDeriv j f) x := by
  have hf : ContDiff ℝ ∞ (f : (Fin n → ℝ) → ℝ) := f.contMDiff.contDiff
  have hfd : DifferentiableAt ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv i j hfd]
  rfl

/-- Check of `LocalCoordinates.IsChristoffelSymbol`: the Christoffel symbols of the flat connection
of `ℝ^n` in Cartesian coordinates are `0`. -/
theorem isChristoffelSymbol_flatConnection_zero (n : ℕ) :
    (LocalCoordinates.cartesian n).IsChristoffelSymbol (flatConnection (Fin n → ℝ)).hessian 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i j
    exact contMDiffOn_const
  · intro k i j x hx
    rfl
  · intro f x hx i j
    have hci : (LocalCoordinates.cartesian n).coordVector i x =
        (Pi.single i (1 : ℝ) : Fin n → ℝ) :=
      (cartesian_coordVector_and_coordDeriv (n := n) i x).2.1
    have hcj : (LocalCoordinates.cartesian n).coordVector j x =
        (Pi.single j (1 : ℝ) : Fin n → ℝ) :=
      (cartesian_coordVector_and_coordDeriv (n := n) j x).2.1
    have hdi (g : (Fin n → ℝ) → ℝ) :
        (LocalCoordinates.cartesian n).coordDeriv i g x = partialDeriv i g x :=
      (cartesian_coordVector_and_coordDeriv (n := n) i x).2.2 g
    have hsecond : (LocalCoordinates.cartesian n).coordDeriv i
        ((LocalCoordinates.cartesian n).coordDeriv j f) x =
        partialDeriv i (partialDeriv j f) x :=
      hdi ((LocalCoordinates.cartesian n).coordDeriv j f)
    rw [hci, hcj, FlatSymbols.hessian_single f x i j, hsecond]
    simp

end Kallenberg.Internal.StochasticGeometry
