/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.BrownianGenerators
import Kallenberg.StochasticGeometry.InducedMetrics
import Kallenberg.StochasticGeometry.TangentProjections
import Kallenberg.StochasticGeometry.RiemannianConnections
import Kallenberg.StochasticGeometry.ConnectionChecks
import Kallenberg.Internal.StochasticGeometry.RestrictConnection
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Auxiliary results: Flat data on the open interval

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTests`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of the hypotheses of the examples on the interval `(0, 1)`: this interval has a metric
induced by that of the line, and a connection, for which the inclusion is affine; the connection is
the Riemannian one, and `x ↦ x²` is a smooth function on the interval. -/
theorem exists_isAffineMap_subtype_val_Ioo :
    ∃ (U : TopologicalSpace.Opens ℝ) (ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U) (D : HessianConnection 𝓘(ℝ, ℝ) U) (φ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯),
      (U : Set ℝ) = Set.Ioo 0 1 ∧ (∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x) ∧
        IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ ∧ D.IsRiemannianConnection ρ ∧ ∀ x : U, φ x = (x : ℝ) ^ 2 := by
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  have hEmb : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((↑) : U → ℝ) :=
    IsSmoothEmbedding.of_opens (I := 𝓘(ℝ, ℝ)) (M := ℝ) U
  have hImm : IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ((↑) : U → ℝ) := hEmb.isImmersion
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isInducedMetric hImm (euclideanMetric ℝ)
  obtain ⟨D, hD, -⟩ := existsUnique_isInducedBy hImm
  have hIso : IsIsometricEmbedding ρ (euclideanMetric ℝ) ((↑) : U → ℝ) := ⟨hEmb, hρ⟩
  have hRiem : D.IsRiemannianConnection ρ :=
    ((Kallenberg.IsIsometricEmbedding.isRiemannianConnection_iff hIso D).1).2 hD
  let φ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯ :=
    ⟨fun x : U ↦ (x : ℝ) ^ 2, (contMDiff_pow 2).comp contMDiff_subtype_val⟩
  refine ⟨U, ρ, D, φ, rfl, hρ, ?_, hRiem, fun x ↦ rfl⟩
  intro f x
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hfContDiff : ContDiffAt ℝ ∞ (f : ℝ → ℝ) (x : ℝ) :=
    f.contMDiff.contDiff.contDiffAt
  have hEq : ∀ᶠ y in 𝓝 x, (f : ℝ → ℝ) ((y : U) : ℝ) = (f.comp ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) y := by
    filter_upwards with y
    rfl
  have htop : embeddedTangentSpace 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x = ⊤ := by
    rw [embeddedTangentSpace]
    have hsurj : Function.Surjective (mvfderiv 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x) := by
      intro w
      obtain ⟨u, hu⟩ := RestrictConnection.mfderiv_subtype_val_surjective (I := 𝓘(ℝ, ℝ)) U x w
      refine ⟨u, ?_⟩
      have hmv : mvfderiv 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x u =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x u := by
        unfold mvfderiv
        rfl
      rw [hmv]
      exact hu
    exact LinearMap.range_eq_top.2 hsurj
  have hNorm : ∀ w ∈ (embeddedTangentSpace 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x)ᗮ,
      fderiv ℝ (f : ℝ → ℝ) (x : ℝ) w = 0 := by
    intro w hw
    rw [htop, Submodule.top_orthogonal_eq_bot] at hw
    have hw0 : w = 0 := by simpa using hw
    rw [hw0, map_zero]
  have hHess := hD (f.comp ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) (f : ℝ → ℝ) x hfContDiff hEq hNorm u v
  rw [hHess]
  change fderiv ℝ (fderiv ℝ (f : ℝ → ℝ)) (x : ℝ)
      (mvfderiv 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x u) (mvfderiv 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x v) =
    pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯)
      (fun y : ℝ => (flatConnection ℝ).hessian f y) x u v
  simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  have hflat := flatConnection_hessian_apply f (x : ℝ)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x u)
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x v)
  rw [hflat, iteratedFDeriv_two_apply]
  rfl

end Kallenberg.Internal.StochasticGeometry
