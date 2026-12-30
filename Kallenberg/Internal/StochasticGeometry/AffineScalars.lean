/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticGeometry.HessianChain
public import Kallenberg.Internal.StochasticGeometry.LineConnection

/-! # Auxiliary results: Scalar affinity and zero Hessian

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], after formula (8) of Chapter 35: a smooth function is affine, as a map to `ℝ`
with the flat connection, iff `∇f = 0`. -/
theorem isAffineMap_real_iff (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) :
    IsAffineMap D (flatConnection ℝ) f ↔ ∀ x, D.hessian f x = 0 := by
  let idR : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  have hid_hess : ∀ y : ℝ, (flatConnection ℝ).hessian idR y = 0 := by
    intro y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    let u' : ℝ := NormedSpace.fromTangentSpace y u
    let v' : ℝ := NormedSpace.fromTangentSpace y v
    change (flatConnection ℝ).hessian idR y u' v' = 0
    rw [LineConnection.real_eval idR y u' v']
    change deriv (deriv (id : ℝ → ℝ)) y * (u' * v') = 0
    rw [deriv_id']
    simp
  constructor
  · intro h x
    have hx := h idR x
    have hcomp : idR.comp f = f := by
      ext y
      rfl
    rw [hcomp] at hx
    rw [hx]
    ext u v
    simp [pullbackBilinearForm, hid_hess]
  · intro h g x
    ext u v
    rw [HessianChain.hessian_comp_deriv D g f x u v]
    rw [show D.hessian f x = 0 from h x]
    simp only [zero_apply, mul_zero, zero_add]
    have hpull : pullbackBilinearForm I 𝓘(ℝ, ℝ) f
        (fun y ↦ (flatConnection ℝ).hessian g y) x u v =
        (flatConnection ℝ).hessian g (f x)
          (mfderiv I 𝓘(ℝ, ℝ) f x u) (mfderiv I 𝓘(ℝ, ℝ) f x v) := by
      simp [pullbackBilinearForm]
    rw [hpull]
    change deriv (deriv ⇑g) (f x) * ((mvfderiv I f x) u * (mvfderiv I f x) v) =
      (flatConnection ℝ).hessian g (f x)
        (NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, ℝ) f x u))
        (NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, ℝ) f x v))
    rw [LineConnection.real_eval]
    rfl

end Kallenberg.Internal.StochasticGeometry
