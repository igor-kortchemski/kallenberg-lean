/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldIntegrals
public import Kallenberg.Internal.StochasticGeometry.FlatSymbols

/-! # Auxiliary results: Second partials and squares

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CoordinateMartingales`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- [kallenberg2021], Lemma 35.4 (i), formula (4): on `ℝ^n`, the operator with
`(∇f)_{ij} = ∂²_{ij} f` is the flat connection, and it satisfies
`(∇f²)_{ij} = 2 f (∇f)_{ij} + 2 ∂_i f ∂_j f`. -/
theorem flatConnection_hessian_single {n : ℕ} (f : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) (x : Fin n → ℝ) (i j : Fin n) :
    (flatConnection (Fin n → ℝ)).hessian f x (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) = partialDeriv i (partialDeriv j f) x ∧
      partialDeriv i (partialDeriv j fun y ↦ f y ^ 2) x = 2 * f x * partialDeriv i (partialDeriv j f) x + 2 * (partialDeriv i f x * partialDeriv j f x) := by
  refine ⟨FlatSymbols.hessian_single f x i j, ?_⟩
  let g : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯ := f * f
  have hfun : (fun y : Fin n → ℝ ↦ f y ^ 2) = ⇑g := by
    funext y
    exact pow_two (f y)
  have hfirst : ∀ k : Fin n,
      mvfderiv 𝓘(ℝ, Fin n → ℝ) f x (Pi.single k (1 : ℝ) : Fin n → ℝ) =
        partialDeriv k f x := by
    intro k
    rw [mvfderiv_eq_fderiv]
    rfl
  have hH2 := FlatSymbols.hessian_single g x i j
  have hmul0 := (flatConnection (Fin n → ℝ)).hessian_mul_self f x
    (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ)
  have hmul : (flatConnection (Fin n → ℝ)).hessian g x
      (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) =
      2 * f x * (flatConnection (Fin n → ℝ)).hessian f x
          (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) +
        2 * (mvfderiv 𝓘(ℝ, Fin n → ℝ) f x (Pi.single i (1 : ℝ) : Fin n → ℝ) *
          mvfderiv 𝓘(ℝ, Fin n → ℝ) f x (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by
    simpa only [g] using hmul0
  calc
    partialDeriv i (partialDeriv j (fun y ↦ f y ^ 2)) x
        = partialDeriv i (partialDeriv j g) x := by rw [hfun]
    _ = (flatConnection (Fin n → ℝ)).hessian g x
          (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) := hH2.symm
    _ = 2 * f x * (flatConnection (Fin n → ℝ)).hessian f x
          (Pi.single i (1 : ℝ) : Fin n → ℝ) (Pi.single j (1 : ℝ) : Fin n → ℝ) +
        2 * (mvfderiv 𝓘(ℝ, Fin n → ℝ) f x (Pi.single i (1 : ℝ) : Fin n → ℝ) *
          mvfderiv 𝓘(ℝ, Fin n → ℝ) f x (Pi.single j (1 : ℝ) : Fin n → ℝ)) := hmul
    _ = 2 * f x * partialDeriv i (partialDeriv j f) x +
        2 * (partialDeriv i f x * partialDeriv j f x) := by
      rw [FlatSymbols.hessian_single f x i j, hfirst i, hfirst j]

end Kallenberg.Internal.StochasticGeometry
