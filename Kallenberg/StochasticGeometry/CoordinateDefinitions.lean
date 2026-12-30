/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionDefinitions

/-! # Definitions: local coordinates, curves and families of versions

[kallenberg2021], Chapter 35. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: smooth functions of smooth functions, local coordinates, Christoffel symbols -/

namespace Manifold

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

variable {I S} in
/-- [kallenberg2021], Theorem 35.5: the smooth function `φ ∘ f` on `S`, for smooth functions
`f^1, …, f^n` on `S` and a smooth function `φ` on `ℝ^n`. -/
def smoothComp {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : Fin n → C^∞⟮I, S; ℝ⟯) : C^∞⟮I, S; ℝ⟯ :=
  ⟨fun x ↦ φ fun i ↦ f i x, hφ.contMDiff.comp (contMDiff_pi_module_iff.2 fun i ↦ (f i).contMDiff)⟩

/-- [kallenberg2021], Chapter 35: local coordinates `x^1, …, x^n` on `S`: a map `z = (x^1, …, x^n)`
which is a diffeomorphism from an open subset of `S`, the domain `z.source`, onto an open subset of
`ℝ^n`. The values of `z` outside its domain are arbitrary. The domain may be empty; if it is not,
then `n` is the dimension of `S`. These are all local coordinates, not only those of the atlas that
defines `S`. Mathlib has the similar `PartialDiffeomorph`, which is declared there to be for
internal use. -/
structure LocalCoordinates (n : ℕ) where
  /-- The coordinates, as a homeomorphism between open sets. -/
  toOpenPartialHomeomorph : OpenPartialHomeomorph S (Fin n → ℝ)
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ toOpenPartialHomeomorph toOpenPartialHomeomorph.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ toOpenPartialHomeomorph.symm toOpenPartialHomeomorph.target

namespace LocalCoordinates

variable {I S} {n : ℕ}

instance : CoeFun (LocalCoordinates I S n) fun _ ↦ S → Fin n → ℝ := ⟨fun z ↦ z.toOpenPartialHomeomorph⟩

/-- The open set on which the coordinates are defined. -/
def source (z : LocalCoordinates I S n) : Set S := z.toOpenPartialHomeomorph.source

/-- The Cartesian coordinates of `ℝ^n`, defined everywhere. -/
def cartesian (n : ℕ) : LocalCoordinates 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) n where
  toOpenPartialHomeomorph := OpenPartialHomeomorph.refl _
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id

/-- The tangent vector `∂_i` at a point `x` of the domain of the coordinates: the one with
`dx^k(∂_i) = 1` for `k = i`, and `0` for `k ≠ i`. It is the image of the unit vector `i` of `ℝ^n` by
the inverse of the derivative of the coordinates. -/
noncomputable def coordVector (z : LocalCoordinates I S n) (i : Fin n) (x : S) : TangentSpace I x :=
  (mvfderiv I z x).inverse (Pi.single i 1)

/-- The partial derivative `∂_i f` in local coordinates, at a point `x` of their domain: the
derivative of `f ∘ z⁻¹` at `z(x)`. It depends only on `f` near `x`. The second derivative
`∂²_{ij} f` is `z.coordDeriv i (z.coordDeriv j f)`. -/
noncomputable def coordDeriv (z : LocalCoordinates I S n) (i : Fin n) (f : S → ℝ) (x : S) : ℝ :=
  partialDeriv i (fun y ↦ f (z.toOpenPartialHomeomorph.symm y)) (z x)

/-- [kallenberg2021], Theorem 35.6 (ii): the functions `Γ k i j = Γ^k_{ij}` are Christoffel symbols
of the operator `D : f ↦ ∇f` in the local coordinates `z`. On the domain of the coordinates they are
smooth, `Γ^k_{ij} = Γ^k_{ji}`, and `(∇f)_{ij} = ∂²_{ij} f - ∑_k Γ^k_{ij} ∂_k f` for every smooth
function `f` on `S`, where `b_{ij} = b(∂_i, ∂_j)` for a bilinear form `b`. Nothing is asked of `D`.
Symbols on one domain do not make `D` a connection: Theorem 35.6 asks for them in a family of
coordinates whose domains cover `S`, and for `D` linear with symmetric values. The upper index comes
first. The values of `Γ` outside the domain are arbitrary. -/
structure IsChristoffelSymbol [IsManifold I ∞ S] (z : LocalCoordinates I S n) (D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S)
    (Γ : Fin n → Fin n → Fin n → S → ℝ) : Prop where
  contMDiffOn : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Γ k i j) z.source
  symm : ∀ k i j, ∀ x ∈ z.source, Γ k i j x = Γ k j i x
  apply_coordVector : ∀ (f : C^∞⟮I, S; ℝ⟯), ∀ x ∈ z.source, ∀ i j,
    D f x (z.coordVector i x) (z.coordVector j x) = z.coordDeriv i (z.coordDeriv j f) x - ∑ k, Γ k i j x * z.coordDeriv k f x

end LocalCoordinates

variable {I S} in
/-- [kallenberg2021], Theorem 35.7 (ii): the bilinear forms `b x` are the form `∇h` on the open set
`U`, for a function `h` that is smooth on `U` only, such as a local coordinate. As in
`HessianConnection.IsConvexOn`, `∇h` at a point `x` of `U` is computed with any smooth function `g`
on `S` that agrees with `h` near `x`. The values of `b` outside `U` are arbitrary. That `U` is open
and that `h` is smooth on `U` are separate hypotheses of the statements: at a point near which `h`
agrees with no smooth function the condition says nothing. -/
def HessianConnection.IsHessianOn [IsManifold I ∞ S] (D : HessianConnection I S) (h : S → ℝ) (U : Set S)
    (b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ g : C^∞⟮I, S; ℝ⟯, ∀ x ∈ U, (∀ᶠ y in 𝓝 x, g y = h y) → b x = D.hessian g x

end Coordinates

/-! ### Definitions: curves on an interval that need not be open -/

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (I) in
/-- The velocity `γ̇_t` of a curve `γ` defined on the interval `J`, a tangent vector at `γ_t`. At an
endpoint of `J` in `J` the derivative is one-sided. If `J` is a single point the velocity is `0`. -/
noncomputable def curveVelocityWithin (γ : ℝ → S) (J : Set ℝ) (t : ℝ) : TangentSpace I (γ t) :=
  mfderivWithin 𝓘(ℝ, ℝ) I γ J t (1 : ℝ)

/-- [kallenberg2021], before Lemma 35.9: `γ` is a geodesic on the interval `J`, of any kind: `J` may
contain one or both of its endpoints, and it may be empty or a single point. It means that `γ`
agrees on `J` with a geodesic on some open interval that contains `J`. If `J` is open this is
`IsGeodesicOn`. The values of `γ` outside `J` do not matter. -/
def IsGeodesicOnInterval [IsManifold I ∞ S] (D : HessianConnection I S) (γ : ℝ → S) (J : Set ℝ) : Prop :=
  J.OrdConnected ∧ ∃ (K : Set ℝ) (η : ℝ → S), J ⊆ K ∧ IsGeodesicOn D η K ∧ Set.EqOn γ η J

end Curves

end Manifold

/-! ### Definitions: assignments of versions to all forms -/

namespace MeasureTheory

section Assignments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 35.1, the properties said to determine `b ↦ b[X]`: the map `B` from
bilinear forms to processes of locally finite variation is additive, `B(df ⊗ dg) = [f(X), g(X)]` as
in (i), and `B(f b) = f(X) · B(b)` as in (ii). Each equality holds up to a null set that may depend
on the forms and the functions. By (ii) with a constant `f`, additivity gives linearity. Neither
adaptedness, nor continuity, nor the formulas for sums `∑ a_i (df_i ⊗ dg_i)` are assumed. -/
structure IsCovariationAssignment (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S) (B : SmoothBilinearForm I S → ℝ≥0 → Ω → ℝ) : Prop where
  hasLocallyFiniteVariation : ∀ b, HasLocallyFiniteVariation P (B b)
  add : ∀ b b', Indistinguishable P (B (b + b')) fun t ω ↦ B b t ω + B b' t ω
  tensor : ∀ (f g : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S), (∀ x, b x = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I g x) x) →
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) (B b)
  smul : ∀ (f : C^∞⟮I, S; ℝ⟯) (b b' : SmoothBilinearForm I S), (∀ x, b' x = f x • b x) →
    Indistinguishable P (B b') (finiteVariationIntegral (fun t ω ↦ f (X t ω)) (B b))

/-- [kallenberg2021], Theorem 35.2 (ii) and (iii) with linearity: the map `L` from forms to
processes is additive, `L(df) = f(X) - f(X_0)` as in (ii), and `L(f α) = ∫ f(X) ∘ dL(α)` as in
(iii), a Fisk–Stratonovich integral. Each equality holds up to a null set that may depend on the
forms and the functions. The formula (3) for sums `∑ a_i dh_i` is not assumed. -/
structure IsFormIntegralAssignment (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S) (L : SmoothOneForm I S → ℝ≥0 → Ω → ℝ) : Prop where
  add : ∀ α α', Indistinguishable P (L (α + α')) fun t ω ↦ L α t ω + L α' t ω
  differential : ∀ (f : C^∞⟮I, S; ℝ⟯) (α : SmoothOneForm I S), (∀ x, α x = mvfderiv I f x) → Indistinguishable P (L α) fun t ω ↦ f (X t ω) - f (X 0 ω)
  smul : ∀ (f : C^∞⟮I, S; ℝ⟯) (α α' : SmoothOneForm I S), (∀ x, α' x = f x • α x) →
    IsStratonovichIntegral 𝓕 P (L α) (fun t ω ↦ f (X t ω)) (L α')

end Assignments

end MeasureTheory
