/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.AffineTests
public import Kallenberg.Internal.StochasticGeometry.BrownianProbe
public import Kallenberg.Internal.StochasticGeometry.ConnectionUnique
public import Kallenberg.Internal.StochasticGeometry.ConvexJets
public import Kallenberg.Internal.StochasticGeometry.ConvexRules
public import Kallenberg.Internal.StochasticGeometry.ConvexTests
public import Kallenberg.Internal.StochasticGeometry.DarlingCriterion
public import Kallenberg.Internal.StochasticGeometry.EndpointExtension
public import Kallenberg.Internal.StochasticGeometry.GeodesicEquations
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
public import Kallenberg.Internal.StochasticGeometry.ShortInterval
public import Kallenberg.Internal.StochasticGeometry.SubmartDrift
public import Kallenberg.StochasticGeometry.ProcessChecks

/-! # Geodesics, affine maps and convex functions

[kallenberg2021], 35.9 to 35.14. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: assignments of versions to all forms -/

namespace Kallenberg

/-! ### 35.9: the equations of geodesics -/

section Geodesics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Check of `IsGeodesicOnInterval`: on an open interval it is `IsGeodesicOn`. -/
theorem isGeodesicOnInterval_iff_isGeodesicOn (D : HessianConnection I S) (γ : ℝ → S) {J : Set ℝ} (hJ : IsOpen J) :
    IsGeodesicOnInterval D γ J ↔ IsGeodesicOn D γ J := by
  exact Kallenberg.Internal.StochasticGeometry.isGeodesicOnInterval_iff_isGeodesicOn D γ hJ

/-- Check of `IsGeodesicOnInterval`: for the flat connection the geodesics on any interval are the
uniform motions on straight lines. -/
theorem isGeodesicOnInterval_flatConnection_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} (hJ : J.OrdConnected) (γ : ℝ → F) :
    IsGeodesicOnInterval (flatConnection F) γ J ↔ ∃ a c : F, ∀ t ∈ J, γ t = a + t • c := by
  exact Kallenberg.Internal.StochasticGeometry.isGeodesicOnInterval_flatConnection_iff hJ γ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- Check of `curveVelocityWithin`: `df(γ̇_t)` is the derivative of `f ∘ γ` at `t`, one-sided at an
endpoint of the interval. -/
theorem mvfderiv_curveVelocityWithin {γ : ℝ → S} {J : Set ℝ} (hJ : J.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) {t : ℝ} (ht : t ∈ J)
    (f : C^∞⟮I, S; ℝ⟯) : mvfderiv I f (γ t) (curveVelocityWithin I γ J t) = derivWithin (fun s ↦ f (γ s)) J t := by
  exact Kallenberg.Internal.StochasticGeometry.mvfderiv_curveVelocityWithin hJ hγ ht f

/-- Existence of geodesics, used in the proofs of [kallenberg2021], Theorems 35.10 and 35.13: for
every tangent vector `u` at `x` there is a geodesic on an open interval around `0` with `γ_0 = x`
and `γ̇_0 = u`. The last condition is written with the derivatives of `f ∘ γ`, for the smooth
functions `f` on `S`. -/
theorem HessianConnection.exists_isGeodesicOn [BoundarylessManifold I S] (D : HessianConnection I S) (x : S) (u : TangentSpace I x) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → S, IsGeodesicOn D γ (Set.Ioo (-ε) ε) ∧ γ 0 = x ∧ ∀ f : C^∞⟮I, S; ℝ⟯, deriv (fun s ↦ f (γ s)) 0 = mvfderiv I f x u := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_exists_isGeodesicOn D x u

/-- [kallenberg2021], Lemma 35.9: let `γ : J → S` be a smooth curve on an interval `J`, which may
contain its endpoints. These conditions are equivalent: `γ` is a geodesic on `J`; (i)
`(f ∘ γ)'' = ∇f(γ̇, γ̇)` on `J`, for every smooth function `f` on `S`; (ii) in all local
coordinates, `γ̈^k = -∑_{i,j} Γ^k_{ij}(γ) γ̇^i γ̇^j` for every `k`, at the times when `γ` is in
their domain; (ii') at every time of `J`, the equations of (ii) hold in some local coordinates
defined near `γ_t`. The derivatives are taken in `J`, so they are one-sided at an endpoint. In (ii)
the indices `i` and `j` are summed, and only `k` is free. -/
theorem isGeodesicOnInterval_tfae [BoundarylessManifold I S] (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) :
    List.TFAE [
      IsGeodesicOnInterval D γ J,
      ∀ t ∈ J, ∀ f : C^∞⟮I, S; ℝ⟯, derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
        D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t),
      ∀ (n : ℕ) (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ), z.IsChristoffelSymbol D.hessian Γ → ∀ t ∈ J, γ t ∈ z.source →
        ∀ k, derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t =
          -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t,
      ∀ t ∈ J, ∃ (n : ℕ) (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ), z.IsChristoffelSymbol D.hessian Γ ∧ γ t ∈ z.source ∧
        ∀ k, derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t =
          -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t] := by
  exact Kallenberg.Internal.StochasticGeometry.isGeodesicOnInterval_tfae D hJ hγ

end Geodesics

/-! ### 35.12: affine and convex maps -/

section AffineConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], Lemma 35.12 (i): a smooth function `f` on `S` is affine iff `f` and `-f` are
convex. -/
theorem isAffineMap_real_iff_isConvex_and_isConvex_neg (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) :
    IsAffineMap D (flatConnection ℝ) f ↔ D.IsConvex f ∧ D.IsConvex (-f) := by
  exact Kallenberg.Internal.StochasticGeometry.isAffineMap_real_iff_isConvex_and_isConvex_neg D f

/-- [kallenberg2021], Lemma 35.12 (ii): if `φ : S → S'` is affine and `f` is convex on `S'`, then
`f ∘ φ` is convex on `S`. -/
theorem HessianConnection.IsConvex.comp_isAffineMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] {D : HessianConnection I S}
    {D' : HessianConnection I' S'} {f : C^∞⟮I', S'; ℝ⟯} (hf : D'.IsConvex f) {φ : C^∞⟮I, S; I', S'⟯} (hφ : IsAffineMap D D' φ) :
    D.IsConvex (f.comp φ) := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_IsConvex_comp_isAffineMap hf hφ

/-- [kallenberg2021], Lemma 35.12 (iii): if `f` is convex on `S` and `h` is a smooth function on
`ℝ`, convex and nondecreasing, then `h ∘ f` is convex on `S`. Here `h` is smooth, so that `h ∘ f` is
smooth and its convexity is defined. -/
theorem HessianConnection.IsConvex.comp_of_convexOn_of_monotone {D : HessianConnection I S} {f : C^∞⟮I, S; ℝ⟯} (hf : D.IsConvex f) {h : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯}
    (hh : ConvexOn ℝ Set.univ h) (hmono : Monotone h) : D.IsConvex (h.comp f) := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_IsConvex_comp_of_convexOn_of_monotone hf hh hmono

end AffineConvex

/-! ### 35.10 and 35.11: affine maps, uniqueness of the connection -/

section AffineMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- [kallenberg2021], Theorem 35.10: for a smooth map `φ` from `(S, D)` to `(S', D')`, these
conditions are equivalent: (i) `φ` is affine; (ii) if `γ` is a geodesic in `S` on an open interval,
then so is `φ ∘ γ` in `S'`; (ii') the same for all intervals, which may contain their endpoints;
(iii) on every filtered probability space that satisfies the usual conditions, if `M` is a
martingale in `S`, then `φ ∘ M` is a martingale in `S'`.

In (ii) the geodesics defined on the whole line are not enough: on `(0, 1)` with the flat connection
they are constant. In (iii) the sample spaces are those of one universe `w`, which is arbitrary. The
implication from (iii) uses a space in `Type w` that carries a Brownian motion, and the implication
to (iii) holds in every universe. -/
theorem isAffineMap_tfae {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [BoundarylessManifold I' S']
    [T2Space S'] [SecondCountableTopology S'] (D : HessianConnection I S) (D' : HessianConnection I' S') (φ : C^∞⟮I, S; I', S'⟯) :
    List.TFAE [
      IsAffineMap D D' φ,
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOn D γ J → IsGeodesicOn D' (fun t ↦ φ (γ t)) J,
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOnInterval D γ J → IsGeodesicOnInterval D' (fun t ↦ φ (γ t)) J,
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D 𝓕 P M → IsConnectionMartingale D' 𝓕 P fun t ω ↦ φ (M t ω)] := by
  exact Kallenberg.Internal.StochasticGeometry.isAffineMap_tfae D D' φ

omit [SecondCountableTopology S] in
/-- [kallenberg2021], Corollary 35.11 (i): a connection is determined by its geodesics. It is even
enough that every geodesic of `D₁`, on any open interval, is a geodesic of `D₂`. The geodesics are
parametrized curves, not only their images. -/
theorem HessianConnection.eq_iff_forall_isGeodesicOn (D₁ D₂ : HessianConnection I S) :
    D₁ = D₂ ↔ ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOn D₁ γ J → IsGeodesicOn D₂ γ J := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_eq_iff_forall_isGeodesicOn D₁ D₂

/-- [kallenberg2021], Corollary 35.11 (ii): a connection is determined by its martingales, on all
filtered probability spaces that satisfy the usual conditions. It is even enough that every
martingale for `D₁` is a martingale for `D₂`. The universe `w` of the sample spaces is arbitrary. -/
theorem HessianConnection.eq_iff_forall_isConnectionMartingale (D₁ D₂ : HessianConnection I S) :
    D₁ = D₂ ↔ ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
      𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D₁ 𝓕 P M → IsConnectionMartingale D₂ 𝓕 P M := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_eq_iff_forall_isConnectionMartingale D₁ D₂

end AffineMaps

/-! ### 35.13: convex functions -/

section ConvexFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- [kallenberg2021], Theorem 35.13: for a smooth function `f` on `S`, these conditions are
equivalent: (i) `f` is convex for the connection `D`; (ii) if `γ` is a geodesic in `S` on an open
interval `J`, then `f ∘ γ` is convex on `J`; (ii') the same for all intervals, which may contain
their endpoints; (iii) on every filtered probability space that satisfies the usual conditions, if
`M` is a martingale in `S`, then `f ∘ M` is a local submartingale. In (ii) the geodesics defined on
the whole line are not enough, see `exists_forall_isGeodesicOn_univ_convexOn_not_isConvex`. The
universe `w` of the sample spaces is arbitrary. -/
theorem HessianConnection.isConvex_tfae (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) :
    List.TFAE [
      D.IsConvex f,
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOn D γ J → ConvexOn ℝ J fun t ↦ f (γ t),
      ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOnInterval D γ J → ConvexOn ℝ J fun t ↦ f (γ t),
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D 𝓕 P M → IsLocalSubmartingale 𝓕 P fun t ω ↦ f (M t ω)] := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_isConvex_tfae D f

end ConvexFunctions

/-- In [kallenberg2021], Theorem 35.13 (ii), the geodesics defined on all of `ℝ` are not enough:
there are a connection on the interval `(0, 1)` and a smooth function `f` that is not convex, such
that `f ∘ γ` is convex on `ℝ` for every geodesic `γ` defined on `ℝ`. Take the flat connection and
`f(x) = -x²`: these geodesics are constant, as they are bounded and of the form `a + c t`. -/
theorem exists_forall_isGeodesicOn_univ_convexOn_not_isConvex :
    ∃ (D : HessianConnection 𝓘(ℝ, ℝ) (⟨Set.Ioo 0 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      (f : C^∞⟮𝓘(ℝ, ℝ), (⟨Set.Ioo 0 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ); ℝ⟯),
      (∀ γ, IsGeodesicOn D γ Set.univ → ConvexOn ℝ Set.univ fun t ↦ f (γ t)) ∧ ¬ D.IsConvex f := by
  exact Kallenberg.Internal.StochasticGeometry.exists_forall_isGeodesicOn_univ_convexOn_not_isConvex

/-! ### 35.14: geodesics and martingales by means of convex functions -/

section ConvexityCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- [kallenberg2021], Theorem 35.14 (Darling): every point `x` of `S` has an open neighborhood `U`
with both properties: (i) a smooth curve `γ` in `U`, on any interval `J`, is a geodesic iff `f ∘ γ`
is convex on `J` for every convex function `f` on `U`; (ii) a semimartingale `X` that almost surely
stays in `U` is a martingale iff `f ∘ X` is a local submartingale for every convex function `f` on
`U`. The convex functions on `U` are smooth on `U` and need not extend to `S`. The set `U` is the
same in both parts, for all curves, all filtered probability spaces that satisfy the usual
conditions, in one arbitrary universe `w`, and all processes. -/
theorem HessianConnection.exists_isOpen_isGeodesicOnInterval_and_isConnectionMartingale_iff (D : HessianConnection I S) (x : S) :
    ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
      (∀ (J : Set ℝ) (γ : ℝ → S), J.OrdConnected → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J → Set.MapsTo γ J U →
        (IsGeodesicOnInterval D γ J ↔ ∀ f : S → ℝ, D.IsConvexOn f U → ConvexOn ℝ J fun t ↦ f (γ t))) ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ X : ℝ≥0 → Ω → S, IsManifoldSemimartingale I 𝓕 P X → (∀ᵐ ω ∂P, ∀ t, X t ω ∈ U) →
          (IsConnectionMartingale D 𝓕 P X ↔ ∀ f : S → ℝ, D.IsConvexOn f U → IsLocalSubmartingale 𝓕 P fun t ω ↦ f (X t ω)) := by
  exact Kallenberg.Internal.StochasticGeometry.HessianConnection_exists_isOpen_isGeodesicOnInterval_and_isConnectionMartingale_iff D x

end ConvexityCriteria

end Kallenberg
