/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Kallenberg.Internal.StochasticGeometry.AdaptedTests
public import Kallenberg.Internal.StochasticGeometry.AffineScalars
public import Kallenberg.Internal.StochasticGeometry.CircleTests
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.FlatConvexity
public import Kallenberg.Internal.StochasticGeometry.LifetimeTests
public import Kallenberg.Internal.StochasticGeometry.LineConnection
public import Kallenberg.Internal.StochasticGeometry.OpenTests
public import Kallenberg.Internal.StochasticGeometry.PatchConnection
public import Kallenberg.Internal.StochasticGeometry.RestrictConnection
public import Kallenberg.Internal.StochasticGeometry.StraightLines

/-! # Checks on connections, convex functions and semimartingales in a manifold

[kallenberg2021], Chapter 35. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib. The scope `ContDiff` is not opened, since its
notation `ω` would exclude `ω` as a variable. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: forms and connections -/

open Manifold

/-! ### Definitions: semimartingales in a manifold -/

namespace Kallenberg

/-! ### Checks: connections -/

section ChecksConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Check of `HessianConnection`: every manifold of the class has a connection. -/
theorem nonempty_hessianConnection [BoundarylessManifold I S] [SecondCountableTopology S] : Nonempty (HessianConnection I S) := by
  exact Kallenberg.Internal.StochasticGeometry.nonempty_hessianConnection

/-- Check of `flatConnection`: `∇f(u, v)` is the second derivative of `f` in the directions `u` and
`v`. -/
theorem flatConnection_hessian_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (x u v : F) :
    (flatConnection F).hessian f x u v = iteratedFDeriv ℝ 2 f x ![u, v] := by
  exact Kallenberg.Internal.StochasticGeometry.flatConnection_hessian_apply f x u v

/-- Check of `HessianConnection` on the line: for every smooth function `Γ` there is exactly one
connection on `ℝ` with `∇f(u, v) = (f'' - Γ f') u v`. So a connection on `ℝ` can differ from
`flatConnection ℝ`, although its curvature is zero. -/
theorem existsUnique_hessianConnection_real {Γ : ℝ → ℝ} (hΓ : ContDiff ℝ ∞ Γ) :
    ∃! D : HessianConnection 𝓘(ℝ, ℝ) ℝ, ∀ (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x u v : ℝ),
      D.hessian f x u v = (deriv (deriv f) x - Γ x * deriv f x) * (u * v) := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_hessianConnection_real hΓ

/-- Check of `IsAffineMap` and of `HessianConnection` on an open subset `U` of `S`: there is exactly
one connection on `U` for which the inclusion is affine. It is the restriction of `D`:
`∇(f|_U) = (∇f)|_U`. -/
theorem existsUnique_isAffineMap_subtypeVal (D : HessianConnection I S) (U : TopologicalSpace.Opens S) :
    ∃! D' : HessianConnection I U, IsAffineMap D' D ⟨((↑) : U → S), contMDiff_subtype_val⟩ := by
  exact Kallenberg.Internal.StochasticGeometry.existsUnique_isAffineMap_subtypeVal D U

end ChecksConnection

/-! ### Checks: affine maps, convex functions, geodesics -/

section ChecksAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- Check of `IsAffineMapOn`: for `U = S` it is `IsAffineMap`. -/
theorem isAffineMapOn_univ_iff (D : HessianConnection I S) (D' : HessianConnection I' S') (φ : C^∞⟮I, S; I', S'⟯) :
    IsAffineMapOn D D' φ Set.univ ↔ IsAffineMap D D' φ := by
  exact Kallenberg.Internal.StochasticGeometry.isAffineMapOn_univ_iff D D' φ

/-- Check of `IsAffineMapOn`: on an open subset `U` it is `IsAffineMap` for the restriction of the
connection to `U`. -/
theorem isAffineMapOn_iff_isAffineMap_restrict (D : HessianConnection I S) (D' : HessianConnection I' S') (U : TopologicalSpace.Opens S)
    {DU : HessianConnection I U} (hDU : IsAffineMap DU D ⟨((↑) : U → S), contMDiff_subtype_val⟩) (φ : S → S') :
    IsAffineMapOn D D' φ U ↔ ∃ h : ContMDiff I I' ∞ fun x : U ↦ φ x, IsAffineMap DU D' ⟨fun x : U ↦ φ x, h⟩ := by
  exact Kallenberg.Internal.StochasticGeometry.isAffineMapOn_iff_isAffineMap_restrict D D' U hDU φ

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- [kallenberg2021], after formula (8) of Chapter 35: a smooth function is affine, as a map to `ℝ`
with the flat connection, iff `∇f = 0`. -/
theorem isAffineMap_real_iff (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) :
    IsAffineMap D (flatConnection ℝ) f ↔ ∀ x, D.hessian f x = 0 := by
  exact Kallenberg.Internal.StochasticGeometry.isAffineMap_real_iff D f

/-- Check of `HessianConnection.IsConvexOn`: for `U = S` it is `HessianConnection.IsConvex`. -/
theorem isConvexOn_univ_iff (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) : D.IsConvexOn f Set.univ ↔ D.IsConvex f := by
  exact Kallenberg.Internal.StochasticGeometry.isConvexOn_univ_iff D f

/-- Check of `HessianConnection.IsConvex`: for the flat connection the smooth convex functions are
the usual ones. -/
theorem flatConnection_isConvex_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) :
    (flatConnection F).IsConvex f ↔ ConvexOn ℝ Set.univ f := by
  exact Kallenberg.Internal.StochasticGeometry.flatConnection_isConvex_iff f

/-- Check of `HessianConnection.IsConvexOn`: for the flat connection, on a convex open set, the
smooth convex functions are the usual ones. -/
theorem flatConnection_isConvexOn_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set F} (hU : IsOpen U)
    (hc : Convex ℝ U) (f : F → ℝ) : (flatConnection F).IsConvexOn f U ↔ ContDiffOn ℝ ∞ f U ∧ ConvexOn ℝ U f := by
  exact Kallenberg.Internal.StochasticGeometry.flatConnection_isConvexOn_iff hU hc f

/-- Check of `IsGeodesicOn`: for the flat connection the geodesics on an open interval are the
uniform motions on straight lines. -/
theorem isGeodesicOn_flatConnection_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected)
    (γ : ℝ → F) : IsGeodesicOn (flatConnection F) γ J ↔ ∃ a c : F, ∀ t ∈ J, γ t = a + t • c := by
  exact Kallenberg.Internal.StochasticGeometry.isGeodesicOn_flatConnection_iff hJ hJ' γ

end ChecksAffine

/-! ### Checks: semimartingales in a manifold, finite lifetimes -/

section ChecksSemimartingale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

omit [BoundarylessManifold I S] [IsProbabilityMeasure P] in
/-- Check of `IsManifoldSemimartingale`: such a process is adapted, for the Borel σ-field of `S`. -/
theorem IsManifoldSemimartingale.adapted [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    Adapted 𝓕 X := by
  exact Kallenberg.Internal.StochasticGeometry.IsManifoldSemimartingale_adapted hX

/-- Check of `IsManifoldSemimartingale` in the flat case: in `ℝ^d` these are the continuous
semimartingales of Chapter 18. -/
theorem isManifoldSemimartingale_iff_isVectorContinuousSemimartingale [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X : ℝ≥0 → Ω → Fin d → ℝ} : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X ↔ IsVectorContinuousSemimartingale 𝓕 P X := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕

/-- Check of `IsManifoldSemimartingale` on an open subset `U` of `S`: a process in `U`, for all
times, is a semimartingale in `U` iff it is one in `S`. -/
theorem isManifoldSemimartingale_opens_iff [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {U : TopologicalSpace.Opens S} {X : ℝ≥0 → Ω → U} :
    IsManifoldSemimartingale I 𝓕 P X ↔ IsManifoldSemimartingale I 𝓕 P fun t ω ↦ (X t ω : S) := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldSemimartingale_opens_iff h𝓕

/-- Check of `IsManifoldSemimartingale` on the circle: a process in the unit circle is a
semimartingale there iff it is one in `ℂ`. -/
theorem isManifoldSemimartingale_circle_iff [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → Circle} :
    IsManifoldSemimartingale (𝓡 1) 𝓕 P X ↔ IsComplexContinuousSemimartingale 𝓕 P fun t ω ↦ (X t ω : ℂ) := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldSemimartingale_circle_iff h𝓕

/-- Check of `IsManifoldSemimartingaleBefore`: for `ζ = ∞` it is `IsManifoldSemimartingale`. -/
theorem isManifoldSemimartingaleBefore_top_iff [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} :
    IsManifoldSemimartingaleBefore I 𝓕 P (fun _ ↦ ⊤) X ↔ IsManifoldSemimartingale I 𝓕 P X := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldSemimartingaleBefore_top_iff h𝓕

/-- Check of `IsManifoldSemimartingaleBefore` in the flat case: in `ℝ^d` it is
`IsContinuousSemimartingaleBefore` for every coordinate. That `ζ` is predictable has to be added
only for `d = 0`. -/
theorem isManifoldSemimartingaleBefore_iff_isContinuousSemimartingaleBefore [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {ζ : Ω → WithTop ℝ≥0} {X : ℝ≥0 → Ω → Fin d → ℝ} :
    IsManifoldSemimartingaleBefore 𝓘(ℝ, Fin d → ℝ) 𝓕 P ζ X ↔
      IsPredictableTime 𝓕 P ζ ∧ ∀ i, IsContinuousSemimartingaleBefore 𝓕 P ζ fun t ω ↦ X t ω i := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldSemimartingaleBefore_iff_isContinuousSemimartingaleBefore h𝓕

end ChecksSemimartingale

end Kallenberg
