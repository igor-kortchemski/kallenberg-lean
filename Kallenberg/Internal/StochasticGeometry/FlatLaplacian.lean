/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
import Kallenberg.Internal.StochasticGeometry.TraceBasis

/-! # Auxiliary results: Flat second derivatives and composition

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricRateOperators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The standard orthonormal basis of `F`, transported to the tangent space of `F` at `x`. -/
private noncomputable def stdTangentBasis {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (x : F) :
    Module.Basis (Fin (Module.finrank ℝ F)) ℝ (TangentSpace 𝓘(ℝ, F) x) :=
  (stdOrthonormalBasis ℝ F).toBasis.map (NormedSpace.fromTangentSpace x).symm.toLinearEquiv

/-- The transported standard basis is orthonormal for the Euclidean metric. -/
private lemma euclideanMetric_inner_stdTangentBasis {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) (i j : Fin (Module.finrank ℝ F)) :
    (euclideanMetric F).inner x (stdTangentBasis x i) (stdTangentBasis x j) =
      if i = j then 1 else 0 := by
  rw [show (euclideanMetric F).inner x (stdTangentBasis x i) (stdTangentBasis x j) =
      inner ℝ (NormedSpace.fromTangentSpace x (stdTangentBasis x i))
        (NormedSpace.fromTangentSpace x (stdTangentBasis x j)) from rfl]
  simp only [stdTangentBasis, Module.Basis.map_apply]
  exact (stdOrthonormalBasis ℝ F).inner_eq_ite i j

/-- The Euclidean metric Laplacian is the trace of the flat Hessian over the standard orthonormal
basis. -/
private lemma metricLaplacian_euclideanMetric_eq_sum {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (x : F) :
    metricLaplacian (euclideanMetric F) (flatConnection F) f x =
      ∑ i, (flatConnection F).hessian f x (stdTangentBasis x i) (stdTangentBasis x i) := by
  rw [metricLaplacian]
  exact metricTrace_eq_sum (euclideanMetric F) x (stdTangentBasis x)
    (euclideanMetric_inner_stdTangentBasis x) ((flatConnection F).hessian f x)

/-- Check of `metricLaplacian`: for the Euclidean metric and the flat connection it is the Laplacian
of Mathlib. -/
theorem metricLaplacian_euclideanMetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯)
    (x : F) : metricLaplacian (euclideanMetric F) (flatConnection F) f x = Laplacian.laplacian (f : F → ℝ) x := by
  rw [metricLaplacian_euclideanMetric_eq_sum,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact flatConnection_hessian_apply f x ((stdOrthonormalBasis ℝ F) i) ((stdOrthonormalBasis ℝ F) i)

/-- The Laplacian of `f ∘ φ` minus the pull-back line Hessian trace of `f` along `φ` is
`(deriv f ∘ φ) • Δφ`. -/
private lemma harmonic_identity {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (φ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x : F) :
    metricLaplacian (euclideanMetric F) (flatConnection F) (f.comp φ) x -
        metricTrace (euclideanMetric F) x
          (pullbackBilinearForm 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (φ : F → ℝ)
            (fun y ↦ (flatConnection ℝ).hessian f y) x) =
      deriv f (φ x) * Laplacian.laplacian (φ : F → ℝ) x := by
  have h1 : metricLaplacian (euclideanMetric F) (flatConnection F) (f.comp φ) x =
      ∑ i, (flatConnection F).hessian (f.comp φ) x (stdTangentBasis x i) (stdTangentBasis x i) :=
    metricLaplacian_euclideanMetric_eq_sum (f.comp φ) x
  have h2 : metricTrace (euclideanMetric F) x
        (pullbackBilinearForm 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (φ : F → ℝ)
          (fun y ↦ (flatConnection ℝ).hessian f y) x) =
      ∑ i, (flatConnection ℝ).hessian f (φ x)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (φ : F → ℝ) x (stdTangentBasis x i))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (φ : F → ℝ) x (stdTangentBasis x i)) := by
    rw [metricTrace_eq_sum (euclideanMetric F) x (stdTangentBasis x)
      (euclideanMetric_inner_stdTangentBasis x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pullbackBilinearForm]
  have h3 : Laplacian.laplacian (φ : F → ℝ) x =
      ∑ i, (flatConnection F).hessian φ x (stdTangentBasis x i) (stdTangentBasis x i) := by
    rw [← metricLaplacian_euclideanMetric φ x, metricLaplacian_euclideanMetric_eq_sum]
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HessianChain.hessian_comp_deriv (flatConnection F) f φ x _ _]
  have hre := LineConnection.real_eval f (φ x)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (φ : F → ℝ) x (stdTangentBasis x i))
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (φ : F → ℝ) x (stdTangentBasis x i))
  rw [hre,
    show mvfderiv 𝓘(ℝ, F) (φ : F → ℝ) x (stdTangentBasis x i) =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ) (φ : F → ℝ) x (stdTangentBasis x i) from rfl]
  ring

/-- Check of `IsHarmonicMap`: for a function on a Euclidean space it means `Δφ = 0`. -/
theorem isHarmonicMap_real_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (φ : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) :
    IsHarmonicMap (euclideanMetric F) (flatConnection F) (flatConnection ℝ) φ ↔ ∀ x, Laplacian.laplacian (φ : F → ℝ) x = 0 := by
  constructor
  · intro h x
    have hfi := harmonic_identity φ (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) x
    rw [h ContMDiffMap.id x] at hfi
    rw [sub_self, zero_eq_mul] at hfi
    have hderiv : deriv ((ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) : ℝ → ℝ) (φ x) = 1 := by
      change deriv (id : ℝ → ℝ) (φ x) = 1
      exact deriv_id (φ x)
    rcases hfi with h0 | h0
    · rw [hderiv] at h0
      exact absurd h0 one_ne_zero
    · exact h0
  · intro hφ f x
    have hfi := harmonic_identity φ f x
    rw [hφ x, mul_zero, sub_eq_zero] at hfi
    exact hfi

end Kallenberg.Internal.StochasticGeometry
