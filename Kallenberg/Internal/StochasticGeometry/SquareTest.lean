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
public import Kallenberg.Internal.StochasticGeometry.BoundedMotion
public import Kallenberg.Internal.StochasticGeometry.TraceTensor
import Kallenberg.Internal.StochasticGeometry.LineConnection

/-! # Auxiliary results: The vacuous harmonic test

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTests`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

universe w

namespace Kallenberg.Internal.StochasticGeometry

/-- A counterexample for the reading of [kallenberg2021], Theorem 35.24, (ii) ⇒ (i), in which the
test uses only Brownian motions defined for all times. The map `φ(x) = x²` from the Euclidean
interval `(0, 1)` to the line is not harmonic. It maps every Brownian motion in `(0, 1)` defined for
all times to a martingale, since there is no such Brownian motion. -/
theorem not_isHarmonicMap_and_forall_isManifoldBrownianMotion {U : TopologicalSpace.Opens ℝ} (hU : (U : Set ℝ) = Set.Ioo 0 1)
    {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U} (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    {D : HessianConnection 𝓘(ℝ, ℝ) U} (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) {φ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯}
    (hφ : ∀ x : U, φ x = (x : ℝ) ^ 2) :
    ¬ IsHarmonicMap ρ D (flatConnection ℝ) φ ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
        ∀ B : ℝ≥0 → Ω → U, IsManifoldBrownianMotion ρ D 𝓕 P B → IsConnectionMartingale (flatConnection ℝ) 𝓕 P fun t ω ↦ φ (B t ω) := by
  constructor
  · intro hHarm
    let x₀ : U := ⟨1 / 2, by
      change (1 / 2 : ℝ) ∈ (U : Set ℝ)
      rw [hU]
      norm_num⟩
    let idR : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
    let q : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨fun y : ℝ => y ^ 2, (contDiff_id.pow 2).contMDiff⟩
    have hq : ∀ y : ℝ, q y = y ^ 2 := fun _ => rfl
    have hφq : φ = q.comp ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ := by
      ext x
      change φ x = q (x : ℝ)
      rw [hφ x]
      exact (hq (x : ℝ)).symm
    have hessφ : D.hessian φ x₀ = (2 : ℝ) • ρ.inner x₀ := by
      have h := BoundedMotion.hessian_square_eq_two_smul hρ hD q hq x₀
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 (ρ.inner x₀), ← hφq] at h
      exact h
    have hcomp : idR.comp φ = φ := by
      ext x
      rfl
    have hleft : metricLaplacian ρ D (idR.comp φ) x₀ = 2 := by
      rw [metricLaplacian, hcomp, hessφ, ← TraceTensor.apply ρ x₀ ((2 : ℝ) • ρ.inner x₀)]
      rw [ContinuousLinearMap.map_smul (TraceTensor.tr ρ x₀) (2 : ℝ) (ρ.inner x₀)]
      rw [TraceTensor.apply ρ x₀ (ρ.inner x₀), metricTrace_inner ρ x₀]
      simp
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
    have hpull : pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (φ : U → ℝ)
        (fun y ↦ (flatConnection ℝ).hessian idR y) x₀ = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      simp [pullbackBilinearForm, hid_hess]
    have hright : metricTrace ρ x₀
        (pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (fun y ↦ (flatConnection ℝ).hessian idR y) x₀) = 0 := by
      rw [hpull]
      exact (TraceTensor.apply ρ x₀ 0).symm.trans (map_zero (TraceTensor.tr ρ x₀))
    have h := hHarm idR x₀
    rw [hleft, hright] at h
    norm_num at h
  · intro Ω m P _ 𝓕 _ h𝓕 B hB
    exact absurd hB (not_isManifoldBrownianMotion_Ioo h𝓕 hU hρ hD B)

end Kallenberg.Internal.StochasticGeometry
