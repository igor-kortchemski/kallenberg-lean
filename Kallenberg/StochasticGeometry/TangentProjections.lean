/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CircleBend
public import Kallenberg.Internal.StochasticGeometry.CircleFrame
public import Kallenberg.Internal.StochasticGeometry.CircleGeodesic
public import Kallenberg.Internal.StochasticGeometry.IdentityHessian
public import Kallenberg.Internal.StochasticGeometry.ImmersionJet
public import Kallenberg.Internal.StochasticGeometry.ProjectionTrace
public import Kallenberg.Internal.StochasticGeometry.RetractionHessian
public import Kallenberg.Internal.StochasticGeometry.RetractionJet
public import Kallenberg.Internal.StochasticGeometry.SmoothProjection
public import Kallenberg.Internal.StochasticGeometry.TangentLift
public import Kallenberg.Internal.StochasticGeometry.TensorImage
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Tangent projections and the Hessian on a submanifold

[kallenberg2021], 35.3, 35.8. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Checks: submanifolds, induced connection -/

section ChecksSubmanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [IsManifold I ∞ S] [BoundarylessManifold I S] [FiniteDimensional ℝ F] in
/-- Check of `embeddedTangentSpace`: its dimension is that of the submanifold. -/
theorem finrank_embeddedTangentSpace {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) (x : S) :
    Module.finrank ℝ (embeddedTangentSpace I φ x) = Module.finrank ℝ E := by
  exact Kallenberg.Internal.StochasticGeometry.finrank_embeddedTangentSpace hφ x

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- Check of `tangentProjectionMatrix`: the matrix `P(x)` is symmetric, `P(x)² = P(x)`, and the
vectors fixed by `P(x)` are those of the tangent space. -/
theorem tangentProjectionMatrix_spec {n : ℕ} (φ : S → EuclideanSpace ℝ (Fin n)) (x : S) :
    (tangentProjectionMatrix I φ x).IsSymm ∧ tangentProjectionMatrix I φ x * tangentProjectionMatrix I φ x = tangentProjectionMatrix I φ x ∧
      ∀ v : EuclideanSpace ℝ (Fin n), (∀ i, ∑ j, tangentProjectionMatrix I φ x i j * v j = v i) ↔ v ∈ embeddedTangentSpace I φ x := by
  exact Kallenberg.Internal.StochasticGeometry.tangentProjectionMatrix_spec φ x

omit [BoundarylessManifold I S] in
/-- Check of `IsOrthogonalRetractionOn`: at a point of `S`, the derivative of the projection is the
linear orthogonal projection onto the tangent space. -/
theorem IsOrthogonalRetractionOn.fderiv_eq {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U : Set F} {π : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (x : S) :
    fderiv ℝ (fun y ↦ φ (π y)) (φ x) = (embeddedTangentSpace I φ x).starProjection := by
  exact Kallenberg.Internal.StochasticGeometry.IsOrthogonalRetractionOn_fderiv_eq hφ hπ x

/-- Check of `HessianConnection.IsInducedByEmbedding`: the induced connection does not depend on the
choice of the projection. -/
theorem HessianConnection.isInducedByEmbedding_congr {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U U' : Set F} {π π' : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (hπ' : IsOrthogonalRetractionOn I φ U' π') (D : HessianConnection I S) :
    D.IsInducedByEmbedding φ π ↔ D.IsInducedByEmbedding φ π' := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_isInducedByEmbedding_congr hφ hπ hπ' D

omit [FiniteDimensional ℝ F] in
/-- Check of `HessianConnection.IsInducedByEmbedding`: the connection induced on the whole space is
the flat connection. -/
theorem isInducedByEmbedding_id_iff (D : HessianConnection 𝓘(ℝ, F) F) : D.IsInducedByEmbedding (id : F → F) id ↔ D = flatConnection F := by
  exact Kallenberg.Internal.StochasticGeometry.isInducedByEmbedding_id_iff D

/-- Check of `IsOrthogonalRetractionOn` on the circle: `z ↦ z / |z|` is the orthogonal projection
onto the unit circle, on the complement of `0`. -/
theorem isOrthogonalRetractionOn_circle {π : ℂ → Circle} (hπ : ∀ z : ℂ, z ≠ 0 → (π z : ℂ) = (‖z‖⁻¹ : ℝ) • z) :
    IsOrthogonalRetractionOn (𝓡 1) (fun z : Circle ↦ (z : ℂ)) {0}ᶜ π := by
  exact Kallenberg.Internal.StochasticGeometry.isOrthogonalRetractionOn_circle hπ

/-- Check of `IsGeodesicOn` on the circle: for the connection induced by `ℂ`, the uniform rotations
are geodesics. -/
theorem isGeodesicOn_circle {U : Set ℂ} {π : ℂ → Circle} (hπ : IsOrthogonalRetractionOn (𝓡 1) (fun z : Circle ↦ (z : ℂ)) U π)
    {D : HessianConnection (𝓡 1) Circle} (hD : D.IsInducedByEmbedding (fun z : Circle ↦ (z : ℂ)) π) (a c : ℝ) :
    IsGeodesicOn D (fun t ↦ Circle.exp (a * t + c)) Set.univ := by
  exact Kallenberg.Internal.StochasticGeometry.isGeodesicOn_circle hπ hD a c

/-- For a smooth embedding `φ` and an orthogonal retraction `π` as in [kallenberg2021], Theorem
35.8, `HessianConnection.IsInducedBy` for `φ` is equivalent to
`HessianConnection.IsInducedByEmbedding` for `φ` and `π`, the formula using the extension `f ∘ π`.
-/
theorem HessianConnection.isInducedBy_iff_isInducedByEmbedding {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U : Set F} {π : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (D : HessianConnection I S) : D.IsInducedBy φ ↔ D.IsInducedByEmbedding φ π := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_isInducedBy_iff_isInducedByEmbedding hφ hπ D

/-- Check of `HessianConnection.IsInducedBy`: an immersion in a Euclidean space induces exactly one
connection. No projection is supposed to exist. -/
theorem existsUnique_isInducedBy {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) : ∃! D : HessianConnection I S, D.IsInducedBy φ := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_isInducedBy hφ

omit [FiniteDimensional ℝ F] in
/-- Check of `HessianConnection.IsInducedBy`: the connection induced on the whole space is the flat
connection. -/
theorem isInducedBy_id_iff (D : HessianConnection 𝓘(ℝ, F) F) : D.IsInducedBy (id : F → F) ↔ D = flatConnection F := by
  exact Kallenberg.Internal.StochasticGeometry.isInducedBy_id_iff D

omit [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- Check of `tangentialProjection`: the image of `Π_x w` in `F` is the orthogonal projection of `w`
onto the tangent space, and `Π_x` is the identity on the tangent vectors. -/
theorem mvfderiv_tangentialProjection {φ : S → F} (hφ : IsImmersion I 𝓘(ℝ, F) ∞ φ) (x : S) :
    (∀ w : F, mvfderiv I φ x (tangentialProjection I φ x w) = (embeddedTangentSpace I φ x).starProjection w) ∧
      ∀ u : TangentSpace I x, tangentialProjection I φ x (mvfderiv I φ x u) = u := by
  exact Kallenberg.Internal.StochasticGeometry.mvfderiv_tangentialProjection hφ x

omit [BoundarylessManifold I S] in
/-- Check of `tangentialCorrection`: it is `0` if `w` is tangent, or if `v` is normal, and its trace
is `0`. This is why the projection of an isotropic local martingale has no drift. -/
theorem tangentialCorrection_eq_zero {n : ℕ} {φ : S → EuclideanSpace ℝ (Fin n)} (hφ : IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ φ) (x : S) :
    (∀ v, ∀ w ∈ embeddedTangentSpace I φ x, tangentialCorrection I φ x v w = 0) ∧
      (∀ v ∈ (embeddedTangentSpace I φ x)ᗮ, ∀ w, tangentialCorrection I φ x v w = 0) ∧
        ∑ i, tangentialCorrection I φ x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  exact Kallenberg.Internal.StochasticGeometry.tangentialCorrection_eq_zero hφ x

/-- Check of `tangentialCorrection` on the circle, at the point `e^{iθ}`: for `v = w` the first unit
vector of `ℝ²` it is `sin θ cos θ ∂_θ`. It is not `0` in general. -/
theorem tangentialCorrection_circle (x : Circle) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) x
        (tangentialCorrection (𝓡 1) (fun z : Circle ↦ !₂[(z : ℂ).re, (z : ℂ).im]) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) =
      ((x : ℂ).re * (x : ℂ).im : ℝ) • (Complex.I * (x : ℂ)) := by
  exact Kallenberg.Internal.StochasticGeometry.tangentialCorrection_circle x

end ChecksSubmanifold

/-- Check of `mapTensor`: `⟨L^{⊗2} c, b⟩ = ⟨c, b(L ·, L ·)⟩`. -/
theorem mapTensor_apply {V W : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (L : V →L[ℝ] W) (c : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ) (b : W →L[ℝ] W →L[ℝ] ℝ) (b' : V →L[ℝ] V →L[ℝ] ℝ) (hb' : ∀ u v, b' u v = b (L u) (L v)) :
    mapTensor L c b = c b' := by
  exact Kallenberg.Internal.StochasticGeometry.mapTensor_apply L c b b' hb'

/-- Check of `mapTensor` in coordinates: if `c` has the matrix `C`, and `L` the matrix `P`, then
`L^{⊗2} c` has the matrix `P C P'`. -/
theorem mapTensor_apply_eq_sum {n k : ℕ} {L : (Fin n → ℝ) →L[ℝ] Fin k → ℝ} {P : Matrix (Fin k) (Fin n) ℝ} (hL : ∀ v, L v = P.mulVec v)
    {c : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ b, c b = ∑ i, ∑ j, C i j * b (Pi.single i 1) (Pi.single j 1)) (b : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ) :
    mapTensor L c b = ∑ i, ∑ j, (P * C * P.transpose) i j * b (Pi.single i 1) (Pi.single j 1) := by
  exact Kallenberg.Internal.StochasticGeometry.mapTensor_apply_eq_sum hL hc b

end Kallenberg
