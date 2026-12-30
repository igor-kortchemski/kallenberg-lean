/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Auxiliary results: Flat identity embeddings

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold
open scoped Topology Manifold

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of the identity of a normed space, as a map to a vector space, is the identity.
-/
theorem IdentityHessian.mvfderiv_id_apply (x : F) (u : TangentSpace 𝓘(ℝ, F) x) :
    mvfderiv 𝓘(ℝ, F) (id : F → F) x u = u := by
  rw [mvfderiv_eq_fderiv, fderiv_id]
  rfl

/-- Two functions that agree near `x` have the same second derivative at `x`. -/
theorem IdentityHessian.fderiv_fderiv_eq {f g : F → ℝ} {x : F} (h : f =ᶠ[𝓝 x] g) :
    fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x :=
  h.fderiv.fderiv_eq

/-- A connection on a normed space is the flat connection iff its Hessians are the second
derivatives. -/
theorem IdentityHessian.eq_flatConnection_iff (D : HessianConnection 𝓘(ℝ, F) F) :
    D = flatConnection F ↔ ∀ (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (x u v : F), D.hessian f x u v = fderiv ℝ (fderiv ℝ f) x u v := by
  constructor
  · rintro rfl f x u v
    rfl
  · intro h
    apply HessianConnection.ext
    apply LinearMap.ext
    intro f
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact h f x u v

end NormedSpace

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The tangent space of the whole space, embedded by the identity, is the whole space. -/
theorem IdentityHessian.embeddedTangentSpace_id (x : F) : embeddedTangentSpace 𝓘(ℝ, F) (id : F → F) x = ⊤ :=
  LinearMap.range_eq_top.2 fun u ↦ ⟨u, IdentityHessian.mvfderiv_id_apply x u⟩

/-- Check of `HessianConnection.IsInducedByEmbedding`: the connection induced on the whole space is
the flat connection. -/
theorem isInducedByEmbedding_id_iff (D : HessianConnection 𝓘(ℝ, F) F) : D.IsInducedByEmbedding (id : F → F) id ↔ D = flatConnection F := by
  rw [IdentityHessian.eq_flatConnection_iff]
  refine forall₄_congr fun f x u v ↦ ?_
  rw [IdentityHessian.mvfderiv_id_apply, IdentityHessian.mvfderiv_id_apply]
  rfl

/-- Check of `HessianConnection.IsInducedBy`: the connection induced on the whole space is the flat
connection. -/
theorem isInducedBy_id_iff (D : HessianConnection 𝓘(ℝ, F) F) : D.IsInducedBy (id : F → F) ↔ D = flatConnection F := by
  rw [IdentityHessian.eq_flatConnection_iff]
  constructor
  · intro h f x u v
    have h1 := h f f x f.contMDiff.contDiff.contDiffAt (Eventually.of_forall fun _ ↦ rfl) (fun w hw ↦ by
      rw [IdentityHessian.embeddedTangentSpace_id, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hw
      rw [hw, map_zero]) u v
    exact h1.trans (congrArg₂ (fun a b : F ↦ fderiv ℝ (fderiv ℝ f) x a b) (IdentityHessian.mvfderiv_id_apply x u)
      (IdentityHessian.mvfderiv_id_apply x v))
  · intro h f g x _ hgf _ u v
    rw [IdentityHessian.mvfderiv_id_apply, IdentityHessian.mvfderiv_id_apply]
    have hgf' : g =ᶠ[𝓝 x] f := hgf
    exact (h f x u v).trans (congrArg (fun L : F →L[ℝ] F →L[ℝ] ℝ ↦ L u v) (IdentityHessian.fderiv_fderiv_eq hgf').symm)

end InnerProductSpace

end Kallenberg.Internal.StochasticGeometry
