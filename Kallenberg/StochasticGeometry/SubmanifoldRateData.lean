/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.GeodesicsAndConvexity
public import Kallenberg.StochasticGeometry.ProcessChecks

/-! # Definitions: submanifolds, metrics, local characteristics and projected processes

[kallenberg2021], 35.3 to 35.21. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Manifold

/-! ### Definitions: submanifolds of a Euclidean space, induced connection -/

section Submanifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- [kallenberg2021], before Lemma 35.3: the tangent space `T_x S` as a subspace of the Euclidean
space `F`, for a smooth submanifold `S` of `F`. A submanifold is given by an embedding `φ : S → F`,
with `IsSmoothEmbedding I 𝓘(ℝ, F) ∞ φ`; the subspace is the image of the derivative of `φ`. -/
noncomputable def embeddedTangentSpace (φ : S → F) (x : S) : Submodule ℝ F := (mvfderiv I φ x).toLinearMap.range

/-- In the setting of [kallenberg2021], Theorem 35.8, `π` is a smooth orthogonal retraction on the
open neighborhood `U` of `φ(S)`. It satisfies `π (φ x) = x`, and for `y ∈ U` the vector
`y - φ (π y)` is orthogonal to the embedded tangent space at `π y`. It is not needed that `π y`
minimize the distance from `y` or that the orthogonal point be unique. The induced connection is
independent of the choice of retraction, see
`Kallenberg.HessianConnection.isInducedByEmbedding_congr`. The values of `π` outside `U` do not
affect the predicate. Since `π` is a function on all of `F`, it can exist only if `S` is nonempty.
-/
structure IsOrthogonalRetractionOn (φ : S → F) (U : Set F) (π : F → S) : Prop where
  isOpen : IsOpen U
  range_subset : Set.range φ ⊆ U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, F) I ∞ π U
  apply_embedding : ∀ x, π (φ x) = x
  orthogonal : ∀ y ∈ U, y - φ (π y) ∈ (embeddedTangentSpace I φ (π y))ᗮ

variable {I} in
/-- [kallenberg2021], Theorem 35.8 (i): `D` is the connection induced on the submanifold `S` of `F`
by the flat connection of `F`, by means of the projection `π`: `∇_S f = φ^{*2} ∇_F (f ∘ π)`. The
function `f ∘ π` is smooth near `S`, and its second derivative is taken there. The definition does
not say that such a connection exists: this is the theorem. -/
def HessianConnection.IsInducedByEmbedding [IsManifold I ∞ S] (D : HessianConnection I S) (φ : S → F) (π : F → S) : Prop :=
  ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x),
    D.hessian f x u v = fderiv ℝ (fderiv ℝ fun y ↦ f (π y)) (φ x) (mvfderiv I φ x u) (mvfderiv I φ x v)

variable {I} in
/-- The induced connection formula of [kallenberg2021], Theorem 35.8 (i), can be given using local
extensions along `φ : S → F`, including for a smooth immersion. Let `f` be smooth on `S`, and let
`g` be smooth near `φ(x)`, with `g ∘ φ = f` near `x` and derivative zero at `φ(x)` in directions
orthogonal to the embedded tangent space. Then `∇_S f(u, v)` at `x` is the second derivative of `g`
in the directions `dφ_x(u)` and `dφ_x(v)`. All such `g` give the same value. For a smooth embedding
with an orthogonal retraction `π` as in Theorem 35.8, one may take `g = f ∘ π`, see
`Kallenberg.HessianConnection.isInducedBy_iff_isInducedByEmbedding`. -/
def HessianConnection.IsInducedBy [IsManifold I ∞ S] (D : HessianConnection I S) (φ : S → F) : Prop :=
  ∀ (f : C^∞⟮I, S; ℝ⟯) (g : F → ℝ) (x : S), ContDiffAt ℝ ∞ g (φ x) → (∀ᶠ y in 𝓝 x, g (φ y) = f y) →
    (∀ w ∈ (embeddedTangentSpace I φ x)ᗮ, fderiv ℝ g (φ x) w = 0) →
      ∀ u v : TangentSpace I x, D.hessian f x u v = fderiv ℝ (fderiv ℝ g) (φ x) (mvfderiv I φ x u) (mvfderiv I φ x v)

/-- [kallenberg2021], before Lemma 35.3: the matrix `P(x)` of the orthogonal projection of `ℝ^n`
onto the tangent space `T_x S`: `P^i_j(x)` is the coordinate `i` of the projection of the unit
vector `j`. -/
noncomputable def tangentProjectionMatrix {n : ℕ} (φ : S → EuclideanSpace ℝ (Fin n)) (x : S) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (embeddedTangentSpace I φ x).starProjection (EuclideanSpace.single j 1) i

/-- [kallenberg2021], Theorem 35.16 and Corollary 35.17: the tangential projection of a vector `w`
of `F`, as a tangent vector of `S` at `x`: the vector `u` of `T_x S` whose image `mvfderiv I φ x u`
is the orthogonal projection of `w` onto `embeddedTangentSpace I φ x`. It is computed from
`⟨dφ(u), dφ(v)⟩ = ⟨w, dφ(v)⟩` for all `v`, and it is meant for an immersion `φ`, see
`Kallenberg.mvfderiv_tangentialProjection`. -/
noncomputable def tangentialProjection (φ : S → F) (x : S) : F →L[ℝ] TangentSpace I x :=
  (pullbackBilinearForm I 𝓘(ℝ, F) φ (fun _ ↦ (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)) x).inverse.comp
    (((mvfderiv I φ x).precomp ℝ).comp (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ))

/-- The vector `Π_x((∂_{Π_x v} P) w)` is tangent to `S` at `x`. Here `P(y)` is the orthogonal
projection in `F` onto the embedded tangent space at `y`, and `Π_x` is `tangentialProjection`. For a
smooth immersion `φ` this expression is bilinear in `v` and `w` and is zero if `w` is tangent. It
measures how `S` is curved in `F`. In the setting of [kallenberg2021], Lemma 35.3 (ii) and Corollary
35.17 (ii), the Itô form of `dY = P(Y) ∘ dX` has a covariation correction `½ d[P(Y), X]`. Its
tangential part is the sum of `½ Π((∂_{Π e_i} P) e_j) d[X^i, X^j]`. -/
noncomputable def tangentialCorrection [FiniteDimensional ℝ F] (φ : S → F) (x : S) (v w : F) : TangentSpace I x :=
  tangentialProjection I φ x (mvfderiv I (fun y ↦ (embeddedTangentSpace I φ y).starProjection w) x (tangentialProjection I φ x v))

end Submanifolds

/-! ### Definitions: contravariant tensors of order two -/

section Tensors

variable {V W : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]

/-- The image `L^{⊗2} c` of a contravariant tensor `c` of order two by a continuous linear map
`L : V → W` satisfies `⟨L^{⊗2} c, b⟩ = ⟨c, b(L ·, L ·)⟩`. A tensor here is a continuous linear form
on the continuous bilinear forms, as in `MeasureTheory.IsLocalDiffusionRate`. If `c` has matrix `C`
in coordinates and `L` has matrix `P`, then the image has matrix `P C P'`, see
`Kallenberg.mapTensor_apply_eq_sum`. The notation `P² C` before Lemma 35.3 of [kallenberg2021]
denotes this tensor action. -/
noncomputable def mapTensor (L : V →L[ℝ] W) (c : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ) : (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] ℝ :=
  c.comp (((L.precomp ℝ).postcomp V).comp (L.precomp (W →L[ℝ] ℝ)))

end Tensors

/-! ### Definitions: Riemannian metrics, isometric embeddings, length and energy -/

section Metrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], before Lemma 35.20: a Riemannian metric `ρ` on `S`: a smooth bilinear form
that is symmetric and positive definite. It is the structure of Mathlib, used as explicit data. No
instance `RiemannianBundle` is declared: the chapter compares metrics on one manifold, and Mathlib
already declares an instance on every inner product space. -/
abbrev SmoothRiemannianMetric : Type _ := Bundle.ContMDiffRiemannianMetric I ∞ E (TangentSpace I : S → Type _)

variable {I S}

/-- The bilinear form of a Riemannian metric. -/
def _root_.Bundle.ContMDiffRiemannianMetric.toSmoothBilinearForm (ρ : SmoothRiemannianMetric I S) : SmoothBilinearForm I S :=
  ⟨ρ.inner, ρ.contMDiff⟩

/-- [kallenberg2021], Appendix 7: the gradient `grad f` at `x`: the tangent vector with
`ρ(grad f, u) = df(u)` for every tangent vector `u`. It is the image of `df` by the inverse of
`u ↦ ρ(u, ·)`, which is invertible in finite dimension. -/
noncomputable def metricGradient (ρ : SmoothRiemannianMetric I S) (f : S → ℝ) (x : S) : TangentSpace I x :=
  (ρ.inner x).inverse (mvfderiv I f x)

/-- The Euclidean metric of an inner product space. It is that of Mathlib, seen as an infinitely
differentiable metric. -/
noncomputable def euclideanMetric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : SmoothRiemannianMetric 𝓘(ℝ, F) F where
  inner := (riemannianMetricVectorSpace F).inner
  symm := (riemannianMetricVectorSpace F).symm
  pos := (riemannianMetricVectorSpace F).pos
  isVonNBounded := (riemannianMetricVectorSpace F).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace F).contMDiff.of_le le_top

/-- Link between the connections of the book and the covariant derivatives of Mathlib:
`∇f(u, v) = u(v f) - (D_u v) f` for every smooth function `f`, smooth vector field `v` and tangent
vector `u`, which is formula (6) of Chapter 35 for `w = D_u v`. In Mathlib `D_u v` is written
`cov v x u`. The relation concerns smooth fields only: a `CovariantDerivative` has arbitrary values
on the fields that are not differentiable. -/
def HessianConnection.IsAssociated (D : HessianConnection I S) (cov : CovariantDerivative I E (TangentSpace I : S → Type _)) : Prop :=
  ∀ (f : C^∞⟮I, S; ℝ⟯) (v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) (u : TangentSpace I x),
    D.hessian f x u (v x) = mvfderiv I (fun y ↦ mvfderiv I f y (v y)) x u - mvfderiv I f x (cov v x u)

/-- [kallenberg2021], before Theorem 35.21: `D` is the canonical, or Riemannian, connection of the
metric `ρ`: the connection of the book associated with the Levi-Civita connection of Mathlib. The
characterizations of Theorem 35.21, and the existence of `D`, are not part of the definition. The
instance used by Mathlib is only declared inside this definition. -/
def HessianConnection.IsRiemannianConnection [FiniteDimensional ℝ E] (D : HessianConnection I S) (ρ : SmoothRiemannianMetric I S) : Prop :=
  letI : Bundle.RiemannianBundle (fun x : S ↦ TangentSpace I x) := ⟨ρ.toRiemannianMetric⟩
  D.IsAssociated (CovariantDerivative.leviCivitaConnection I S)

/-- The speed `‖γ̇_t‖` of a curve `γ` on the interval `J`, for the metric `ρ`. At an endpoint of `J`
in `J` the derivative is one-sided. -/
noncomputable def curveSpeed (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (J : Set ℝ) (t : ℝ) : ℝ :=
  √(ρ.inner (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t))

/-- [kallenberg2021], before Lemma 35.20: the length `∫_J ‖γ̇_t‖ dt` of a curve `γ` on the interval
`J`, in `[0, ∞]`: it can be infinite if `J` is not compact. -/
noncomputable def curveLength (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (J : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in J, ENNReal.ofReal (curveSpeed ρ γ J t)

/-- [kallenberg2021], before Lemma 35.20: the energy `∫_J ½ ‖γ̇_t‖² dt` of a curve `γ` on the
interval `J`, in `[0, ∞]`. -/
noncomputable def curveEnergy (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (J : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ t in J, ENNReal.ofReal (curveSpeed ρ γ J t ^ 2 / 2)

section Embeddings

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- [kallenberg2021], Lemma 35.20: the metric `ρ'` on `S'` is induced by the metric `ρ` on `S` and
the map `φ : S' → S`: `ρ' = φ^{*2} ρ`. That there is such a metric, for an immersion `φ`, is the
lemma. -/
def IsInducedMetric (ρ' : SmoothRiemannianMetric I' S') (ρ : SmoothRiemannianMetric I S) (φ : S' → S) : Prop :=
  ∀ x, ρ'.inner x = pullbackBilinearForm I' I φ ρ.inner x

/-- [kallenberg2021], Theorem 35.21 (v): `φ` is an isometric embedding of the Riemannian manifold
`(S', ρ')` into `(S, ρ)`: a smooth embedding for which `ρ'` is the induced metric. It preserves the
length of the tangent vectors. It need not preserve the distances. -/
structure IsIsometricEmbedding (ρ' : SmoothRiemannianMetric I' S') (ρ : SmoothRiemannianMetric I S) (φ : S' → S) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding I' I ∞ φ
  isInducedMetric : IsInducedMetric ρ' ρ φ

end Embeddings

/-! ### Definitions: Lie derivative of a bilinear form, geodesics of a metric, normal coordinates -/

/-- [kallenberg2021], Theorem A7.4 (iv): the Lie derivative of the bilinear form `b` along the
vector field `u`, at the vector fields `v` and `w` and the point `x`:
`(𝓛_u b)(v, w) = u(b(v, w)) - b([u, v], w) - b(v, [u, w])`. The bracket is that of Mathlib, with
`[u, v] f = u(v f) - v(u f)`. For smooth fields the value depends only on `v(x)` and `w(x)`, see
`Kallenberg.exists_smoothBilinearForm_eq_lieDerivative`. -/
noncomputable def lieDerivativeBilinearForm (u : ∀ x : S, TangentSpace I x) (b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (v w : ∀ x : S, TangentSpace I x) (x : S) : ℝ :=
  mvfderiv I (fun y ↦ b y (v y) (w y)) x (u x) - b x (VectorField.mlieBracket I u v x) (w x) - b x (v x) (VectorField.mlieBracket I u w x)

/-- `γ` is a geodesic of the metric `ρ` on the open interval `J`: it is smooth on `J`, and on every
compact interval `[a, b]` in `J` it is a critical point of the energy among the curves with the same
endpoints: for every smooth family of curves `h_s`, for `s` near `0`, with `h_0 = γ`,
`h_s(a) = γ(a)` and `h_s(b) = γ(b)`, the energy of `h_s` on `[a, b]` has derivative `0` at `s = 0`.
No connection is used. This is needed for `LocalCoordinates.IsNormalAt`. For the comparison with the
geodesics of the Riemannian connection, see `Kallenberg.isMetricGeodesicOn_iff_isGeodesicOn`. -/
def IsMetricGeodesicOn (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (J : Set ℝ) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J ∧ ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ J → ∀ h : ℝ → ℝ → S,
    (∀ t ∈ Set.Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ h p.1 p.2) (0, t)) → (∀ t ∈ Set.Icc a b, h 0 t = γ t) →
      (∀ᶠ s in 𝓝 (0 : ℝ), h s a = γ a ∧ h s b = γ b) → HasDerivAt (fun s ↦ (curveEnergy ρ (h s) (Set.Icc a b)).toReal) 0 0

namespace LocalCoordinates

variable {n : ℕ}

/-- [kallenberg2021], before Theorem 35.21: the matrix `ρ_{ij} = ρ(∂_i, ∂_j)` of the metric in local
coordinates, at a point `x` of their domain. The numbers `ρ^{ij}` of the book are the entries of the
inverse matrix. -/
noncomputable def metricMatrix (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) (x : S) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ρ.inner x (z.coordVector i x) (z.coordVector j x)

/-- [kallenberg2021], Theorem 35.21 (iii): the functions
`Γ^k_{ij} = ½ ∑_l ρ^{kl} (∂_i ρ_{lj} + ∂_j ρ_{il} - ∂_l ρ_{ij})`, in local coordinates. The upper
index `k` comes first, as in `LocalCoordinates.IsChristoffelSymbol`. -/
noncomputable def metricChristoffel (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) (k i j : Fin n) (x : S) : ℝ :=
  1 / 2 * ∑ l, (z.metricMatrix ρ x)⁻¹ k l * (z.coordDeriv i (fun y ↦ z.metricMatrix ρ y l j) x + z.coordDeriv j (fun y ↦ z.metricMatrix ρ y i l) x -
    z.coordDeriv l (fun y ↦ z.metricMatrix ρ y i j) x)

/-- [kallenberg2021], before Theorem 35.21: the local coordinates `z` are normal around the point
`x`, for the metric `ρ`: `x` is in their domain, the vectors `∂_i` are orthonormal at `x`, and every
geodesic through `x` that stays in the domain is, in the coordinates, a uniform motion on a straight
line. The geodesics are those **of the metric**. With the geodesics of the connection itself,
condition (i) of Theorem 35.21 would not characterize the Riemannian connection, see
`Kallenberg.exists_not_isRiemannianConnection_and_christoffelSymbol_eq_zero`. The coordinates of `x`
need not be `0`. -/
structure IsNormalAt (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) (x : S) : Prop where
  mem_source : x ∈ z.source
  metricMatrix_eq_one : z.metricMatrix ρ x = 1
  eq_add_smul : ∀ (γ : ℝ → S) (J : Set ℝ) (t₀ : ℝ), IsMetricGeodesicOn ρ γ J → t₀ ∈ J → γ t₀ = x → Set.MapsTo γ J z.source →
    ∃ c : Fin n → ℝ, ∀ t ∈ J, z (γ t) = z x + (t - t₀) • c

end LocalCoordinates

end Metrics

end Manifold

namespace MeasureTheory

/-! ### Definitions: normal drift -/

section NormalDrift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 35.8 (ii): the process `X` in the submanifold `S` of `ℝ^n`, given by
the embedding `φ`, has the drift `H · C`, orthogonal to `S`: the process `C` is almost surely
continuous and nondecreasing, `H` is bounded and measurable in `(t, ω)`, with `H_t` orthogonal to
the tangent space at `X_t` for every `t`, and every coordinate of `φ(X) - H · C` is a continuous
local martingale. `C_t` is measurable for each `t`. Neither `H` nor `C` is assumed adapted; by the
theorem they can be chosen progressive and adapted. It is the vector `H_t` that is orthogonal to the
tangent space, and not each of its coordinates. -/
structure IsNormalDrift {n : ℕ} (φ : S → EuclideanSpace ℝ (Fin n)) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (C : ℝ≥0 → Ω → ℝ) : Prop where
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω
  monotone : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω
  measurable_clock : ∀ t, Measurable (C t)
  measurable : Measurable (Function.uncurry H)
  bounded : ∃ K : ℝ, ∀ t ω, ‖H t ω‖ ≤ K
  orthogonal : ∀ t ω, H t ω ∈ (embeddedTangentSpace I φ (X t ω))ᗮ
  isContinuousLocalMartingale : ∀ i, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ φ (X t ω) i - finiteVariationIntegral (fun s ω ↦ H s ω i) C t ω

end NormalDrift

/-! ### Definitions: local drift and diffusion rates -/

section Rates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 35.15: `A ≪ λ` almost surely, for a process `A` and Lebesgue
measure `λ`: almost surely the path is continuous, of locally finite variation, and the measure
`|dA|` is absolutely continuous. -/
def IsAbsolutelyContinuousProcess (P : Measure Ω) (A : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ ∧
    pathVariationMeasure (fun t ↦ A t ω) ≪ lebesgueNNReal

/-- [kallenberg2021], formula (9) of Chapter 35: `A` is a version of the process `A_f` of the
semimartingale `X` in `S`, for the connection `D` and the smooth function `f`: it is adapted and,
almost surely, continuous, of locally finite variation and `0` at time `0`, and `f(X) - ½ ∇f[X] - A`
is a continuous local martingale. The process `C_b` of formula (9) is `b[X]`, given by
`IsManifoldCovariation`. -/
structure IsConnectionDriftProcess [IsManifold I ∞ S] (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S) (f : C^∞⟮I, S; ℝ⟯)
    (A : ℝ≥0 → Ω → ℝ) : Prop where
  isManifoldSemimartingale : IsManifoldSemimartingale I 𝓕 P X
  adapted : Adapted 𝓕 A
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω
  zero : ∀ᵐ ω ∂P, A 0 ω = 0
  hasLocallyFiniteVariation : HasLocallyFiniteVariation P A
  exists_covariation : ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V ∧
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - V t ω / 2 - A t ω

/-- [kallenberg2021], Theorem 35.15 (i): the random tangent vectors `A_t`, at the points `X_t`, are
the local drift, or intrinsic drift rate, of the semimartingale `X` in `S` for the connection `D`:
for every smooth `f`, the process `f(X) - ½ ∇f[X] - ∫_0^· df(A_s) ds` is a continuous local
martingale. The processes `df(A)` are progressive, and almost surely integrable on bounded time
intervals: in Lean the integral of a function that is not integrable is `0`. The existence of `A` is
the theorem; it requires that the processes `A_f` of formula (9) be absolutely continuous. Two
processes `A` which are equal `dt ⊗ P`-almost everywhere and which both satisfy the requirement of
progressivity are local drifts together. -/
structure IsLocalDrift [IsManifold I ∞ S] (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)) : Prop where
  isManifoldSemimartingale : IsManifoldSemimartingale I 𝓕 P X
  isStronglyProgressive : ∀ f : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕 fun t ω ↦ mvfderiv I f (X t ω) (A t ω)
  lintegral_lt_top : ∀ f : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    ∫⁻ s in Set.Ioc 0 t, ‖mvfderiv I f (X s ω) (A s ω)‖ₑ ∂lebesgueNNReal < ⊤
  exists_covariation : ∀ f : C^∞⟮I, S; ℝ⟯, ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V ∧
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      f (X t ω) - V t ω / 2 - ∫ s in Set.Ioc 0 t, mvfderiv I f (X s ω) (A s ω) ∂lebesgueNNReal

variable (I) in
/-- [kallenberg2021], Theorem 35.15 (ii): the random tensors `C_t`, at the points `X_t`, are the
local diffusion rates of the semimartingale `X` in `S`: `b[X] = ∫_0^· ⟨C_s, b⟩ ds` for every
bilinear form `b`. A contravariant tensor of order two at a point `x` is an element of `T_x ⊗ T_x`,
that is, a linear form `b ↦ ⟨C, b⟩` on the bilinear forms on `T_x`. It is symmetric if it has the
same value at `b` and at `(u, v) ↦ b(v, u)`. The processes `⟨C, b⟩` are progressive, and almost
surely integrable on bounded time intervals. No connection is needed. The existence of `C` is the
theorem, and that `C` is nonnegative is not part of the definition. Two processes `C` which are
equal `dt ⊗ P`-almost everywhere, and which are both symmetric for every `t` and `ω` and satisfy the
requirement of progressivity, are local diffusion rates together. -/
structure IsLocalDiffusionRate [IsManifold I ∞ S] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ) : Prop where
  isManifoldSemimartingale : IsManifoldSemimartingale I 𝓕 P X
  symm : ∀ t ω, ∀ b b' : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ,
    (∀ u v, b' u v = b v u) → C t ω b' = C t ω b
  isStronglyProgressive : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦ C t ω (b (X t ω))
  lintegral_lt_top : ∀ b : SmoothBilinearForm I S, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖C s ω (b (X s ω))‖ₑ ∂lebesgueNNReal < ⊤
  isManifoldCovariation : ∀ b : SmoothBilinearForm I S,
    IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) fun t ω ↦ ∫ s in Set.Ioc 0 t, C s ω (b (X s ω)) ∂lebesgueNNReal

/-- [kallenberg2021], formula (10) of Chapter 35: `X` solves the local martingale problem with the
rates `A` and `C`: for every smooth `f`, the process `f(X) - ∫_0^· (½ ⟨C_s, ∇f⟩ + df(A_s)) ds` is a
continuous local martingale. The rates are as in `IsLocalDrift` and `IsLocalDiffusionRate`:
progressive, almost surely integrable on bounded time intervals, and `C` symmetric. That they are
the rates of `X` is not assumed: it is a consequence, see
`Kallenberg.isLocalDrift_and_isLocalDiffusionRate_iff`. -/
structure IsRateMartingaleProblemSolution [IsManifold I ∞ S] (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω))
    (C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ) : Prop where
  isManifoldSemimartingale : IsManifoldSemimartingale I 𝓕 P X
  symm : ∀ t ω, ∀ b b' : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ,
    (∀ u v, b' u v = b v u) → C t ω b' = C t ω b
  isStronglyProgressive_drift : ∀ f : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕 fun t ω ↦ mvfderiv I f (X t ω) (A t ω)
  isStronglyProgressive_diffusion : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦ C t ω (b (X t ω))
  lintegral_drift_lt_top : ∀ f : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    ∫⁻ s in Set.Ioc 0 t, ‖mvfderiv I f (X s ω) (A s ω)‖ₑ ∂lebesgueNNReal < ⊤
  lintegral_diffusion_lt_top : ∀ b : SmoothBilinearForm I S, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    ∫⁻ s in Set.Ioc 0 t, ‖C s ω (b (X s ω))‖ₑ ∂lebesgueNNReal < ⊤
  isContinuousLocalMartingale : ∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousLocalMartingale 𝓕 P fun t ω ↦
    f (X t ω) - ∫ s in Set.Ioc 0 t, (1 / 2 * C s ω (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (A s ω)) ∂lebesgueNNReal

/-- The vectors `A_t` are the local drift of `X` on `[0, ζ)`, for the connection `D`: for some
optional times `σ n` announcing `ζ`, the process `X^{σ n}` has the local drift `A_t` for `t ≤ σ n`,
`t < ζ`, and `0` afterwards. For `ζ = ∞` and rates that are progressive on all of `ℝ₊` this is
`IsLocalDrift`, see `Kallenberg.isLocalDriftBefore_top_iff`. It is needed for Corollary 35.17 of
[kallenberg2021], where the projected process can have a finite lifetime. -/
def IsLocalDriftBefore [IsManifold I ∞ S] (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S)
    (A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω)) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ n, IsManifoldSemimartingale I 𝓕 P (stoppedProcess X (σ n)) ∧ ∀ f : C^∞⟮I, S; ℝ⟯,
    IsStronglyProgressive 𝓕 (fun t ω ↦ if (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ n ω then mvfderiv I f (X t ω) (A t ω) else 0) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ n ω then mvfderiv I f (X s ω) (A s ω) else 0‖ₑ ∂lebesgueNNReal < ⊤) ∧
        ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ n)) (fun x ↦ D.hessian f x) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦
          f (stoppedProcess X (σ n) t ω) - V t ω / 2 -
            ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ n ω then mvfderiv I f (X s ω) (A s ω) else 0) ∂lebesgueNNReal

variable (I) in
/-- The tensors `C_t` are the local diffusion rates of `X` on `[0, ζ)`: before `ζ` they are
symmetric and, for some optional times `σ n` announcing `ζ`, the process `X^{σ n}` has the local
diffusion rates `C_t` for `t ≤ σ n`, `t < ζ`, and `0` afterwards. For `ζ = ∞` and rates that are
progressive on all of `ℝ₊` this is `IsLocalDiffusionRate`, see
`Kallenberg.isLocalDiffusionRateBefore_top_iff`. -/
def IsLocalDiffusionRateBefore [IsManifold I ∞ S] (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S)
    (C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ) : Prop :=
  (∀ (t : ℝ≥0) ω, (t : WithTop ℝ≥0) < ζ ω → ∀ b b' : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ, (∀ u v, b' u v = b v u) → C t ω b' = C t ω b) ∧
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ n, ∀ b : SmoothBilinearForm I S,
      IsStronglyProgressive 𝓕 (fun t ω ↦ if (t : WithTop ℝ≥0) < ζ ω ∧ (t : WithTop ℝ≥0) ≤ σ n ω then C t ω (b (X t ω)) else 0) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ n ω then C s ω (b (X s ω)) else 0‖ₑ ∂lebesgueNNReal < ⊤) ∧
          IsManifoldCovariation I 𝓕 P (stoppedProcess X (σ n)) (fun x ↦ b x) fun t ω ↦
            ∫ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ n ω then C s ω (b (X s ω)) else 0) ∂lebesgueNNReal

end Rates

/-! ### Definitions: the projection equation -/

section Projections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {Ω : Type*} {m : MeasurableSpace Ω}

omit [ChartedSpace H S] in
/-- The lifetime `ζ` is an explosion time of the process `X` in a topological space `S`: almost
surely, if `ζ < ∞`, then no compact subset of `S` contains all the values of `X` before `ζ`. The
process may return to a compact set after it has left it: this is not an eventual escape. For a
Euclidean space this is `IsExplosionTime`. So a process that is continuous on `[0, ζ)` has no limit
in `S` at `ζ`, if `ζ < ∞`. -/
def IsManifoldExplosionTime (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S) : Prop :=
  ∀ᵐ ω ∂P, ζ ω ≠ ⊤ → ∀ K : Set S, IsCompact K → ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω ∧ X t ω ∉ K

/-- A projection solution `Y` before `ζ`, in the setting before Lemma 35.3 of [kallenberg2021],
takes values in `S` and has `φ(Y_0)` measurable for `𝓕 0`. It satisfies the Fisk–Stratonovich
equation `Y^i_t = Y^i_0 + ∑_j ∫_0^t P^i_j(Y_s) ∘ dX^j_s` in ambient coordinates, where `P(x)`
projects orthogonally onto the embedded tangent space at `x`. For some optional times announcing
`ζ`, the equation for the stopped processes holds up to indistinguishability. Since `Y` takes values
in `S`, `P` need only be evaluated there. The initial point may be random, and the lifetime may be
finite, for instance for `S = (0, 1)`. Existence, uniqueness and adaptation to the filtration
generated by `X` and `Y_0` are separate properties of solutions. -/
def IsStratonovichProjectionBefore {n : ℕ} (φ : S → EuclideanSpace ℝ (Fin n)) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (Y : ℝ≥0 → Ω → S) : Prop :=
  Measurable[𝓕 0] (fun ω ↦ φ (Y 0 ω)) ∧ ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ k, ∃ J : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
    (∀ i j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ stoppedProcess X (σ k) t ω j)
      (fun t ω ↦ tangentProjectionMatrix I φ (stoppedProcess Y (σ k) t ω) i j) (J i j)) ∧
    ∀ i, Indistinguishable P (fun t ω ↦ φ (stoppedProcess Y (σ k) t ω) i) fun t ω ↦ φ (Y 0 ω) i + ∑ j, J i j t ω

/-- [kallenberg2021], before Lemma 35.3: `Y` is the projection `π_S(X)` of the semimartingale `X` in
`ℝ^n` onto the submanifold `S`, with its lifetime `ζ`: a solution of the projection equation on
`[0, ζ)`, with `ζ > 0`, that cannot be continued: if `ζ < ∞`, then no compact subset of `S` contains
the whole path before `ζ`. If the filtration is complete, changing the values of `Y` from `ζ` on
does not affect this predicate. If `S` is compact, then `ζ = ∞` almost surely. -/
structure IsMaximalProjection {n : ℕ} (φ : S → EuclideanSpace ℝ (Fin n)) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (Y : ℝ≥0 → Ω → S) : Prop where
  isStratonovichProjectionBefore : IsStratonovichProjectionBefore I φ 𝓕 P ζ X Y
  pos : ∀ᵐ ω ∂P, 0 < ζ ω
  isManifoldExplosionTime : IsManifoldExplosionTime P ζ Y

end Projections

/-! ### Definitions: isotropic martingales, Brownian motion on a Riemannian manifold -/

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 35.22: `M` is an isotropic martingale in the Riemannian
manifold `(S, ρ)`: a martingale such that `[f(M)] = [g(M)]` almost surely for all smooth functions
`f` and `g` with `|grad f| = |grad g|` everywhere on `S`. The connection `D` is meant to be the
Riemannian connection of `ρ`. The formula `b[M] = (tr b)(M) · T` is Theorem 35.22 and not the
definition. -/
structure IsIsotropicMartingale (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (M : ℝ≥0 → Ω → S) : Prop where
  isConnectionMartingale : IsConnectionMartingale D 𝓕 P M
  exists_covariation : ∀ f g : C^∞⟮I, S; ℝ⟯,
    (∀ x, ρ.inner x (metricGradient ρ f x) (metricGradient ρ f x) = ρ.inner x (metricGradient ρ g x) (metricGradient ρ g x)) →
      ∃ C : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω)) C ∧
        IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ g (M t ω)) (fun t ω ↦ g (M t ω)) C

/-- `M` is an isotropic martingale in the Riemannian manifold `(S, ρ)` on `[0, ζ)`: for some
optional times `σ k` announcing `ζ`, every `M^{σ k}` is an isotropic martingale. It is needed for
[kallenberg2021], Lemma 35.3 (iii), where the projected process can have a finite lifetime. -/
def IsIsotropicMartingaleBefore (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (M : ℝ≥0 → Ω → S) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ k, IsIsotropicMartingale ρ D 𝓕 P (stoppedProcess M (σ k))

/-- [kallenberg2021], before Theorem 35.22: `B` is a Brownian motion in the Riemannian manifold
`(S, ρ)`, defined for all times: an isotropic martingale with `ρ[B]_t = n t`, where `n` is the
dimension. For `n > 0` this says that the rate is constant and equal to `1`; for `n = 0` the
quadratic variation is `0`. The starting point is any random point. The connection `D` is meant to
be the Riemannian connection of `ρ`. For a Brownian motion with a finite lifetime, see
`IsManifoldBrownianMotionBefore`. -/
structure IsManifoldBrownianMotion (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (B : ℝ≥0 → Ω → S) : Prop where
  isIsotropicMartingale : IsIsotropicMartingale ρ D 𝓕 P B
  isManifoldCovariation : IsManifoldCovariation I 𝓕 P B ρ.inner fun t _ ↦ Module.finrank ℝ E * (t : ℝ)

/-- A Brownian motion `B` in the Riemannian manifold `(S, ρ)` up to `ζ` has optional times `σ k`
announcing `ζ` such that every `B^{σ k}` is an isotropic martingale for `ρ` and the connection `D`,
with `ρ[B^{σ k}]_t = n (t ∧ σ k)`, where `n` is the model dimension. In the Riemannian setting, `D`
is the Riemannian connection of `ρ`. This lifetime formulation is used for [kallenberg2021],
Theorems 35.22 (iii) and 35.24. Maximality of the lifetime can be required separately through
`IsManifoldExplosionTime`. -/
def IsManifoldBrownianMotionBefore (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (ζ : Ω → WithTop ℝ≥0) (B : ℝ≥0 → Ω → S) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ k, IsIsotropicMartingale ρ D 𝓕 P (stoppedProcess B (σ k)) ∧
    IsManifoldCovariation I 𝓕 P (stoppedProcess B (σ k)) ρ.inner (stoppedProcess (fun t _ ↦ Module.finrank ℝ E * (t : ℝ)) (σ k))

end Riemannian

end MeasureTheory
