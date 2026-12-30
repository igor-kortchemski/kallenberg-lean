/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.ImmersionJet
public import Kallenberg.Internal.StochasticGeometry.RetractionJet
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Independence of retraction

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TangentProjections`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section RetractionHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [IsManifold I ∞ S] [BoundarylessManifold I S] [FiniteDimensional ℝ F] in
/-- For an orthogonal retraction `π` and a smooth function `f` on the submanifold, the function
`f ∘ π` is smooth near the points of the submanifold. -/
theorem RetractionHessian.contDiffAt_comp {φ : S → F} {U : Set F} {π : F → S} (hπ : IsOrthogonalRetractionOn I φ U π) (f : C^∞⟮I, S; ℝ⟯) (x : S) :
    ContDiffAt ℝ ∞ (fun y ↦ f (π y)) (φ x) :=
  (f.contMDiff.contMDiffAt.comp (φ x) (hπ.contMDiffOn.contMDiffAt (hπ.isOpen.mem_nhds (hπ.range_subset ⟨x, rfl⟩)))).contDiffAt

omit [BoundarylessManifold I S] in
/-- For an orthogonal retraction `π` and a smooth function `f` on the submanifold, the derivative of
`f ∘ π` at a point of the submanifold is `0` in the normal directions. -/
theorem RetractionHessian.fderiv_comp_normal {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U : Set F} {π : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (f : C^∞⟮I, S; ℝ⟯) (x : S) {w : F} (hw : w ∈ (embeddedTangentSpace I φ x)ᗮ) :
    fderiv ℝ (fun y ↦ f (π y)) (φ x) w = 0 := by
  have h : tangentialProjection I φ x w = 0 := TangentLift.mvfderiv_injective hφ.isImmersion x <| by
    rw [(mvfderiv_tangentialProjection hφ.isImmersion x).1 w, (Submodule.starProjection_apply_eq_zero_iff _).2 hw, map_zero]
  rw [RetractionJet.fderiv_comp_apply hφ hπ x f w, h, map_zero]

omit [BoundarylessManifold I S] in
/-- For an orthogonal retraction `π`, the second derivative of `f ∘ π` in two tangent directions at
a point of the submanifold is the derivative of `y ↦ df_y(Π_y w)`, which does not involve `π`. -/
theorem RetractionHessian.fderiv_fderiv_comp {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U : Set F} {π : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x) :
    fderiv ℝ (fderiv ℝ fun y ↦ f (π y)) (φ x) (mvfderiv I φ x u) (mvfderiv I φ x v) =
      mvfderiv I (fun y ↦ mvfderiv I f y (tangentialProjection I φ y (mvfderiv I φ x v))) x u :=
  (ImmersionJet.jet hφ.isImmersion f (RetractionHessian.contDiffAt_comp hπ f x) (.of_forall fun y ↦ congrArg f (hπ.apply_embedding y))
    (fun _ hw ↦ RetractionHessian.fderiv_comp_normal hφ hπ f x hw) u v).symm

/-- For a smooth embedding `φ` and an orthogonal retraction `π` as in [kallenberg2021], Theorem
35.8, `HessianConnection.IsInducedBy` for `φ` is equivalent to
`HessianConnection.IsInducedByEmbedding` for `φ` and `π`, the formula using the extension `f ∘ π`.
-/
theorem HessianConnection_isInducedBy_iff_isInducedByEmbedding {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U : Set F} {π : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (D : HessianConnection I S) : D.IsInducedBy φ ↔ D.IsInducedByEmbedding φ π := by
  refine ⟨fun hD f x u v ↦ ?_, fun hD f g x hg hgf hn u v ↦ ?_⟩
  · rw [ImmersionJet.formula hφ.isImmersion hD, RetractionHessian.fderiv_fderiv_comp hφ hπ]
  · rw [hD f x u v, RetractionHessian.fderiv_fderiv_comp hφ hπ, ImmersionJet.jet hφ.isImmersion f hg hgf hn]

/-- Check of `HessianConnection.IsInducedByEmbedding`: the induced connection does not depend on the
choice of the projection. -/
theorem HessianConnection_isInducedByEmbedding_congr {φ : S → F} (hφ : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ) {U U' : Set F} {π π' : F → S}
    (hπ : IsOrthogonalRetractionOn I φ U π) (hπ' : IsOrthogonalRetractionOn I φ U' π') (D : HessianConnection I S) :
    D.IsInducedByEmbedding φ π ↔ D.IsInducedByEmbedding φ π' :=
  (HessianConnection_isInducedBy_iff_isInducedByEmbedding hφ hπ D).symm.trans (HessianConnection_isInducedBy_iff_isInducedByEmbedding hφ hπ' D)

end RetractionHessian

end Kallenberg.Internal.StochasticGeometry
