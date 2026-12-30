/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.FlatMetric
public import Kallenberg.Internal.StochasticGeometry.IsometricHessian
public import Kallenberg.Internal.StochasticGeometry.MetricConnection
public import Kallenberg.Internal.StochasticGeometry.MetricCriteria
public import Kallenberg.Internal.StochasticGeometry.NormalSymbols
public import Kallenberg.Internal.StochasticGeometry.WrongNormals
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Characterizations of the Riemannian connection

[kallenberg2021], 35.21. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### The Riemannian connection -/

section RiemannianConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- [kallenberg2021], Theorem 35.21, existence and uniqueness: a Riemannian metric has exactly one
Riemannian connection. With `isRiemannianConnection_tfae`, each of the conditions there determines
the same unique connection. -/
theorem existsUnique_isRiemannianConnection [T2Space S] (ρ : SmoothRiemannianMetric I S) : ∃! D : HessianConnection I S, D.IsRiemannianConnection ρ := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_isRiemannianConnection ρ

/-- [kallenberg2021], Theorem 35.21 (i)–(iii): the following are equivalent, for a connection `D` on
a Riemannian manifold:
* `D` is the Riemannian connection, defined by the Levi-Civita connection of Mathlib;
* (i) in all normal coordinates around any point `x`, the Christoffel symbols are `0` at `x`;
* (i) around any point `x` there are normal coordinates in which they are `0` at `x`;
* (ii) `∇f = ½ 𝓛_{grad f} ρ`;
* (iii) in all local coordinates, the Christoffel symbols are
  `½ ρ^{kl} (∂_i ρ_{lj} + ∂_j ρ_{il} - ∂_l ρ_{ij})`;
* (iii) around any point there are local coordinates in which they are. The normal coordinates are
  those of the metric, see `LocalCoordinates.IsNormalAt`. Condition (v) is in
  `IsIsometricEmbedding.isRiemannianConnection_iff`. -/
theorem isRiemannianConnection_tfae [T2Space S] (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) :
    List.TFAE [D.IsRiemannianConnection ρ,
      ∀ (x : S) (z : LocalCoordinates I S (Module.finrank ℝ E)) (Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → S → ℝ),
        z.IsNormalAt ρ x → z.IsChristoffelSymbol D.hessian Γ → ∀ k i j, Γ k i j x = 0,
      ∀ x : S, ∃ (z : LocalCoordinates I S (Module.finrank ℝ E))
        (Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → S → ℝ),
          z.IsNormalAt ρ x ∧ z.IsChristoffelSymbol D.hessian Γ ∧ ∀ k i j, Γ k i j x = 0,
      ∀ (f : C^∞⟮I, S; ℝ⟯) (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
        D.hessian f x (v x) (w x) = 1 / 2 * lieDerivativeBilinearForm (metricGradient ρ f) ρ.inner v w x,
      ∀ (n : ℕ) (z : LocalCoordinates I S n), z.IsChristoffelSymbol D.hessian (z.metricChristoffel ρ),
      ∀ x : S, ∃ z : LocalCoordinates I S (Module.finrank ℝ E), x ∈ z.source ∧ z.IsChristoffelSymbol D.hessian (z.metricChristoffel ρ)] := by
  exact Kallenberg.Internal.StochasticGeometry.isRiemannianConnection_tfae ρ D

/-- [kallenberg2021], Theorem 35.21 (iv): for the Euclidean metric the Riemannian connection is the
flat connection. -/
theorem isRiemannianConnection_euclideanMetric_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (D : HessianConnection 𝓘(ℝ, F) F) : D.IsRiemannianConnection (euclideanMetric F) ↔ D = flatConnection F := by
  exact Kallenberg.Internal.StochasticGeometry.isRiemannianConnection_euclideanMetric_iff D

/-- [kallenberg2021], Theorem 35.21 (v): for every isometric embedding `φ` of `(S, ρ)` into a
Euclidean space, the Riemannian connection is the connection induced by `φ`; also in the form of
Theorem 35.8, with a projection `π`. That an isometric embedding exists is a hypothesis and not a
claim. As the left side does not involve `φ`, all isometric embeddings induce the same connection.
-/
theorem IsIsometricEmbedding.isRiemannianConnection_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ρ : SmoothRiemannianMetric I S} {φ : S → F} (hφ : IsIsometricEmbedding ρ (euclideanMetric F) φ) (D : HessianConnection I S) :
    (D.IsRiemannianConnection ρ ↔ D.IsInducedBy φ) ∧
      ∀ (U : Set F) (π : F → S), IsOrthogonalRetractionOn I φ U π → (D.IsRiemannianConnection ρ ↔ D.IsInducedByEmbedding φ π) := by
  exact Kallenberg.Internal.StochasticGeometry.IsIsometricEmbedding_isRiemannianConnection_iff hφ D

/-- Condition (i) of [kallenberg2021], Theorem 35.21, does not characterize the Riemannian
connection if normal coordinates are defined with the geodesics of the connection `D` itself. On `ℝ`
with the Euclidean metric there is a `D`, namely `∇f = f'' - f'`, that is not the Riemannian
connection, although around every point `x` there are coordinates that are normal in this sense, and
in all of them the Christoffel symbol is `0` at `x`. -/
theorem exists_not_isRiemannianConnection_and_christoffelSymbol_eq_zero :
    ∃ (D : HessianConnection 𝓘(ℝ, ℝ) ℝ) (N : LocalCoordinates 𝓘(ℝ, ℝ) ℝ 1 → ℝ → Prop),
      (∀ z x, N z x ↔ x ∈ z.source ∧ z.metricMatrix (euclideanMetric ℝ) x = 1 ∧
        ∀ (γ : ℝ → ℝ) (J : Set ℝ) (t₀ : ℝ), IsGeodesicOn D γ J → t₀ ∈ J → γ t₀ = x → Set.MapsTo γ J z.source →
          ∃ c : Fin 1 → ℝ, ∀ t ∈ J, z (γ t) = z x + (t - t₀) • c) ∧
        ¬ D.IsRiemannianConnection (euclideanMetric ℝ) ∧ (∀ x, ∃ z, N z x) ∧
          ∀ x z Γ, N z x → z.IsChristoffelSymbol D.hessian Γ → ∀ k i j, Γ k i j x = 0 := by
  exact Kallenberg.Internal.StochasticGeometry.exists_not_isRiemannianConnection_and_christoffelSymbol_eq_zero

end RiemannianConnection

end Kallenberg
