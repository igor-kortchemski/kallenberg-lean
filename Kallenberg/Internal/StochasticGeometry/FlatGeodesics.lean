/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.EnergyEquation
public import Kallenberg.Internal.StochasticGeometry.FlatMetric
public import Kallenberg.Internal.StochasticGeometry.FlatSymbols
public import Kallenberg.Internal.StochasticGeometry.KoszulSymbols
public import Kallenberg.Internal.StochasticGeometry.MetricConnection
public import Kallenberg.Internal.StochasticGeometry.StraightLines

/-! # Auxiliary results: Affine lines and Cartesian coordinates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`: the
geodesics of the Euclidean metric are the uniform motions on straight lines, and the Cartesian
coordinates are normal. The space `Fin n → ℝ` carries the supremum norm, so its Euclidean metric is
given by its values and not by an inner product space. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- Check of `IsMetricGeodesicOn`: for the Euclidean metric the geodesics are the uniform motions on
straight lines. -/
theorem isMetricGeodesicOn_euclideanMetric_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J : Set ℝ}
    (hJ : IsOpen J) (hJ' : J.OrdConnected) (γ : ℝ → F) : IsMetricGeodesicOn (euclideanMetric F) γ J ↔ ∃ a c : F, ∀ t ∈ J, γ t = a + t • c :=
  (isMetricGeodesicOn_iff_isGeodesicOn FlatMetric.isRiemannianConnection_flatConnection γ J).trans (isGeodesicOn_flatConnection_iff hJ hJ' γ)

section Cartesian

variable {n : ℕ}

/-- The matrix of the Euclidean metric of `ℝ^n` in Cartesian coordinates is the identity at every
point. -/
theorem FlatGeodesics.metricMatrix_cartesian (ρ : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))
    (hρ : ∀ x u v : Fin n → ℝ, ρ.inner x u v = ∑ i, u i * v i) (x : Fin n → ℝ) : (LocalCoordinates.cartesian n).metricMatrix ρ x = 1 := by
  ext i j
  change ρ.inner x ((LocalCoordinates.cartesian n).coordVector i x) ((LocalCoordinates.cartesian n).coordVector j x) = _
  rw [(cartesian_coordVector_and_coordDeriv i x).2.1, (cartesian_coordVector_and_coordDeriv j x).2.1]
  refine (hρ x (Pi.single i 1) (Pi.single j 1)).trans ?_
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- The Christoffel symbols of the Euclidean metric of `ℝ^n` in Cartesian coordinates are zero at
every point. -/
theorem FlatGeodesics.metricChristoffel_cartesian (ρ : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))
    (hρ : ∀ x u v : Fin n → ℝ, ρ.inner x u v = ∑ i, u i * v i) (k i j : Fin n) (x : Fin n → ℝ) :
    (LocalCoordinates.cartesian n).metricChristoffel ρ k i j x = 0 := by
  have h : ∀ a b c : Fin n, (LocalCoordinates.cartesian n).coordDeriv a (fun y ↦ (LocalCoordinates.cartesian n).metricMatrix ρ y b c) x = 0 := by
    intro a b c
    simp only [FlatGeodesics.metricMatrix_cartesian ρ hρ]
    rw [(cartesian_coordVector_and_coordDeriv a x).2.2]
    simp [partialDeriv]
  simp [LocalCoordinates.metricChristoffel, h]

/-- The Riemannian connection of the Euclidean metric of `ℝ^n` is the flat connection. The norm of
`Fin n → ℝ` plays no role. -/
theorem FlatGeodesics.eq_flatConnection {ρ : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)}
    (hρ : ∀ x u v : Fin n → ℝ, ρ.inner x u v = ∑ i, u i * v i) {D : HessianConnection 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)}
    (hD : D.IsRiemannianConnection ρ) : D = flatConnection (Fin n → ℝ) := by
  have hx : ∀ x : Fin n → ℝ, x ∈ (LocalCoordinates.cartesian n).source := fun x ↦ Set.mem_univ x
  refine HessianConnection.ext (LinearMap.ext fun f ↦ ContMDiffSection.ext fun x ↦ ?_)
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [eq_sum_apply_coordVector (LocalCoordinates.cartesian n) (hx x) (D.hessian f x),
    eq_sum_apply_coordVector (LocalCoordinates.cartesian n) (hx x) ((flatConnection (Fin n → ℝ)).hessian f x)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(KoszulSymbols.symbols hD (LocalCoordinates.cartesian n)).apply_coordVector f x (hx x),
    (isChristoffelSymbol_flatConnection_zero n).apply_coordVector f x (hx x)]
  simp [FlatGeodesics.metricChristoffel_cartesian ρ hρ]

/-- The geodesics of the Euclidean metric of `ℝ^n` are the uniform motions on straight lines. The
norm of `Fin n → ℝ` plays no role. -/
theorem FlatGeodesics.isMetricGeodesicOn_iff {ρ : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)}
    (hρ : ∀ x u v : Fin n → ℝ, ρ.inner x u v = ∑ i, u i * v i) {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected) (γ : ℝ → Fin n → ℝ) :
    IsMetricGeodesicOn ρ γ J ↔ ∃ a c : Fin n → ℝ, ∀ t ∈ J, γ t = a + t • c := by
  obtain ⟨D, hD, -⟩ := existsUnique_isRiemannianConnection ρ
  rw [isMetricGeodesicOn_iff_isGeodesicOn hD, FlatGeodesics.eq_flatConnection hρ hD]
  exact isGeodesicOn_flatConnection_iff hJ hJ' γ

/-- Check of `LocalCoordinates.IsNormalAt`, `LocalCoordinates.metricMatrix` and
`LocalCoordinates.metricChristoffel`: for the Euclidean metric of `ℝ^n` the Cartesian coordinates
are normal around every point, the matrix is the identity, and the Christoffel symbols are `0`. This
includes `n = 0`. -/
theorem isNormalAt_cartesian {n : ℕ} (ρ : SmoothRiemannianMetric 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) (hρ : ∀ x u v : Fin n → ℝ, ρ.inner x u v = ∑ i, u i * v i)
    (x : Fin n → ℝ) : (LocalCoordinates.cartesian n).IsNormalAt ρ x ∧ (LocalCoordinates.cartesian n).metricMatrix ρ x = 1 ∧
      ∀ k i j, (LocalCoordinates.cartesian n).metricChristoffel ρ k i j x = 0 := by
  have hm := FlatGeodesics.metricMatrix_cartesian ρ hρ x
  refine ⟨⟨Set.mem_univ x, hm, fun γ J t₀ hγ ht₀ hx _ ↦ ?_⟩, hm, fun k i j ↦ FlatGeodesics.metricChristoffel_cartesian ρ hρ k i j x⟩
  obtain ⟨a, c, h⟩ := (FlatGeodesics.isMetricGeodesicOn_iff hρ hγ.1 hγ.2.1 γ).1 hγ
  refine ⟨c, fun t ht ↦ ?_⟩
  change γ t = x + (t - t₀) • c
  rw [← hx, h t ht, h t₀ ht₀, sub_smul]
  abel

end Cartesian

end Kallenberg.Internal.StochasticGeometry
