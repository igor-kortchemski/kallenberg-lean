/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.StochasticEquations.Definitions
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.MeasureTheory.Group.Circle

/-! # Definitions: forms, connections and processes in a manifold

[kallenberg2021], Chapter 35. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib. The scope `ContDiff` is not opened, since its
notation `ω` would exclude `ω` as a variable. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: forms and connections -/

namespace Manifold

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], start of Chapter 35: a form on `S`: a linear form on every tangent space,
depending smoothly on the point. -/
abbrev SmoothOneForm : Type _ := Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : S ↦ TangentSpace I x →L[ℝ] ℝ⟯

/-- [kallenberg2021], start of Chapter 35: a bilinear form on `S`: a bilinear form on every tangent
space, depending smoothly on the point. It need not be symmetric. -/
abbrev SmoothBilinearForm : Type _ :=
  Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯

/-- [kallenberg2021], formula (4) of Chapter 35: a connection on `S`, as in the book: a linear map
`f ↦ ∇f` from the smooth functions to the symmetric bilinear forms, such that
`∇f² = 2 f ∇f + 2 df ⊗ df`. The name refers to the footnote there: such an operator is also called a
Hessian. In differential geometry this is a torsion-free connection on the tangent bundle. That `∇f`
at `x` depends only on `f` near `x`, and the form `∂²_{ij} - Γ^k_{ij} ∂_k` in coordinates, are
theorems and not part of the definition. -/
@[ext]
structure HessianConnection where
  /-- The operator `f ↦ ∇f`. -/
  hessian : C^∞⟮I, S; ℝ⟯ →ₗ[ℝ] SmoothBilinearForm I S
  symm : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x), hessian f x u v = hessian f x v u
  hessian_mul_self : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S) (u v : TangentSpace I x),
    hessian (f * f) x u v = 2 * f x * hessian f x u v + 2 * (mvfderiv I f x u * mvfderiv I f x v)

variable {S}

/-- [kallenberg2021], start of Chapter 35: the bilinear form `α ⊗ β`, with
`(α ⊗ β)(u, v) = α(u) β(v)`. -/
noncomputable def tensorForm (α β : ∀ x : S, TangentSpace I x →L[ℝ] ℝ) (x : S) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (α x).smulRight (β x)

variable {I} in
/-- [kallenberg2021], before Lemma 35.12: the smooth function `f` is convex for the connection:
`∇f(u, u) ≥ 0` for every tangent vector `u`. -/
def HessianConnection.IsConvex (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯) : Prop :=
  ∀ (x : S) (u : TangentSpace I x), 0 ≤ D.hessian f x u u

variable {I} in
/-- [kallenberg2021], before Lemma 35.12 and Theorem 35.14: the function `f` is smooth and convex on
`U`, meant for an open set `U`. As `f` is only given on `U`, the form `∇f` at a point `x` of `U` is
computed with any smooth function `g` on `S` that agrees with `f` near `x`. There is one, and `∇g`
at `x` does not depend on it. -/
def HessianConnection.IsConvexOn (D : HessianConnection I S) (f : S → ℝ) (U : Set S) : Prop :=
  ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U ∧ ∀ g : C^∞⟮I, S; ℝ⟯, ∀ x ∈ U, (∀ᶠ y in 𝓝 x, g y = f y) → ∀ u : TangentSpace I x, 0 ≤ D.hessian g x u u

end Forms

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']

variable (I I') in
/-- [kallenberg2021], formula (1) of Chapter 35: the pull-back `φ^* α` of a form by a smooth map
`φ : S → S'`, with `(φ^* α)(u) = α(φ ∘ u)`. The push-forward `φ ∘ u` of a tangent vector is its
image by the derivative `mfderiv I I' φ x`. -/
noncomputable def pullbackOneForm (φ : S → S') (α : ∀ y : S', TangentSpace I' y →L[ℝ] ℝ) (x : S) : TangentSpace I x →L[ℝ] ℝ :=
  (α (φ x)).comp (mfderiv I I' φ x)

variable (I I') in
/-- [kallenberg2021], formula (1) of Chapter 35: the pull-back `φ^{*2} b` of a bilinear form by a
smooth map `φ : S → S'`, with `(φ^{*2} b)(u, v) = b(φ ∘ u, φ ∘ v)`. -/
noncomputable def pullbackBilinearForm (φ : S → S') (b : ∀ y : S', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) (x : S) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ((mfderiv I I' φ x).precomp ℝ).comp ((b (φ x)).comp (mfderiv I I' φ x))

variable [IsManifold I ∞ S] [IsManifold I' ∞ S']

/-- [kallenberg2021], formula (8) of Chapter 35: the smooth map `φ` from `(S, D)` to `(S', D')` is
affine: `∇(f ∘ φ) = φ^{*2} (∇' f)` for every smooth function `f` on `S'`. -/
def IsAffineMap (D : HessianConnection I S) (D' : HessianConnection I' S') (φ : C^∞⟮I, S; I', S'⟯) : Prop :=
  ∀ (f : C^∞⟮I', S'; ℝ⟯) (x : S), D.hessian (f.comp φ) x = pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x

/-- [kallenberg2021], formula (8) of Chapter 35, on a part of `S`: the map `φ` is smooth and affine
on `U`, meant for an open set `U`. The form `∇(f ∘ φ)` at a point `x` of `U` is computed with any
smooth function `g` on `S` that agrees with `f ∘ φ` near `x`, as for `HessianConnection.IsConvexOn`.
So no connection on `U` is needed. For `U = S` this is `IsAffineMap`. -/
def IsAffineMapOn (D : HessianConnection I S) (D' : HessianConnection I' S') (φ : S → S') (U : Set S) : Prop :=
  ContMDiffOn I I' ∞ φ U ∧ ∀ (f : C^∞⟮I', S'; ℝ⟯) (g : C^∞⟮I, S; ℝ⟯), ∀ x ∈ U, (∀ᶠ y in 𝓝 x, g y = f (φ y)) →
    D.hessian g x = pullbackBilinearForm I I' φ (fun y ↦ D'.hessian f y) x

end Maps

section Flat

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option backward.isDefEq.respectTransparency false in
/-- The second derivative of a smooth function on a normed space is a smooth section. It is needed
in the data of `flatConnection`. -/
theorem contMDiff_fderiv_fderiv {f : F → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞ fun x : F ↦
      Bundle.TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) x
        (fderiv ℝ (fderiv ℝ f) x) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by simp)
  intro x
  rw [Bundle.contMDiffAt_section]
  convert! h2.contMDiff.contMDiffAt (x := x)
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

set_option synthInstance.maxHeartbeats 200000 in
-- the instances on spaces of maps between tangent spaces are found slowly
/-- [kallenberg2021], after Theorem 35.6: the flat connection on a vector space: `∇f` is the second
derivative of `f`. For `F = ℝ^n` it has the coordinates `∂²_{ij} f`. -/
noncomputable def flatConnection : HessianConnection 𝓘(ℝ, F) F where
  hessian :=
    { toFun := fun f ↦ ⟨fun x ↦ fderiv ℝ (fderiv ℝ f) x, contMDiff_fderiv_fderiv F f.contMDiff.contDiff⟩
      map_add' := by
        intro f g
        have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
        have hg : ContDiff ℝ ∞ g := g.contMDiff.contDiff
        have h1 : fderiv ℝ (⇑(f + g)) = fderiv ℝ f + fderiv ℝ g := by
          funext y
          exact fderiv_add (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
        ext1 x
        change fderiv ℝ (fderiv ℝ (⇑(f + g))) x = fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x
        rw [h1]
        exact fderiv_add ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
          ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      map_smul' := by
        intro c f
        have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
        have h1 : fderiv ℝ (⇑(c • f)) = c • fderiv ℝ f := by
          funext y
          exact fderiv_const_smul (hf.differentiable (by simp) y) c
        ext1 x
        change fderiv ℝ (fderiv ℝ (⇑(c • f))) x = c • fderiv ℝ (fderiv ℝ f) x
        rw [h1]
        exact fderiv_const_smul ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x) c }
  symm := by
    intro f x u v
    have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
    exact (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) u v
  hessian_mul_self := by
    intro f x u v
    have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
    have hd : ∀ y, DifferentiableAt ℝ f y := fun y ↦ hf.differentiable (by simp) y
    have hd2 : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
    have h1 : fderiv ℝ (⇑(f * f)) = fun y ↦ (2 * f y) • fderiv ℝ f y := by
      funext y
      have h := fderiv_mul (hd y) (hd y)
      rw [show (⇑(f * f) : F → ℝ) = ⇑f * ⇑f from rfl, h, two_mul, add_smul]
    have h2 : fderiv ℝ (fun y ↦ (2 * f y) • fderiv ℝ f y) x =
        (2 * f x) • fderiv ℝ (fderiv ℝ f) x + (fderiv ℝ (fun y ↦ 2 * f y) x).smulRight (fderiv ℝ f x) :=
      fderiv_fun_smul ((hd x).const_mul 2) hd2
    have h3 : fderiv ℝ (fun y ↦ 2 * f y) x = (2 : ℝ) • fderiv ℝ f x := fderiv_const_mul (hd x) 2
    have h4 : ∀ w : F, mvfderiv 𝓘(ℝ, F) f x w = fderiv ℝ f x w := fun w ↦ by
      rw [mvfderiv_eq_fderiv]
      rfl
    have h5 : ∀ w z : F, fderiv ℝ (fderiv ℝ (⇑(f * f))) x w z =
        2 * f x * fderiv ℝ (fderiv ℝ f) x w z + 2 * (fderiv ℝ f x w * fderiv ℝ f x z) := by
      intro w z
      rw [h1, h2, h3]
      change (2 * f x) * fderiv ℝ (fderiv ℝ f) x w z + (2 * fderiv ℝ f x w) * fderiv ℝ f x z = _
      ring
    exact (h5 u v).trans (congrArg (fun r : ℝ ↦ 2 * f x * fderiv ℝ (fderiv ℝ f) x u v + 2 * r)
      (congrArg₂ (fun r s : ℝ ↦ r * s) (h4 u) (h4 v)).symm)

end Flat

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- [kallenberg2021], before Lemma 35.9: `γ` is a geodesic on the open interval `J`, possibly empty
or unbounded: an affine map from `J`, with the flat connection, to `(S, D)`. The values of `γ`
outside `J` do not matter. For an interval containing an endpoint, the statement to use is that `γ`
is a geodesic on a larger open interval, or that it extends to one. It is a parametrized curve, not
only its image. The differential equation of geodesics is a theorem and not the definition. -/
def IsGeodesicOn (D : HessianConnection I S) (γ : ℝ → S) (J : Set ℝ) : Prop :=
  IsOpen J ∧ J.OrdConnected ∧ IsAffineMapOn (flatConnection ℝ) D γ J

end Curves

end Manifold

open Manifold

/-! ### Definitions: semimartingales in a manifold -/

namespace MeasureTheory

section Semimartingales

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 35.1: `X` is a semimartingale in the manifold `S`: almost
surely it is continuous, and `f(X)` is a real continuous semimartingale for every smooth function
`f` on `S`. The process is defined for all times. That `X` is adapted is a consequence, see
`Kallenberg.IsManifoldSemimartingale.adapted`. -/
structure IsManifoldSemimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S) : Prop where
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω
  isContinuousSemimartingale : ∀ f : C^∞⟮I, S; ℝ⟯, IsContinuousSemimartingale 𝓕 P fun t ω ↦ f (X t ω)

/-- `X` is a semimartingale in the manifold `S` on `[0, ζ)`: for some optional times `σ n`
announcing `ζ`, every `X^{σ n}` is a semimartingale in `S`. This is
`IsContinuousSemimartingaleBefore` for a manifold. The values of `X` from the time `ζ` on are points
of `S`, there is no added point; if the filtration is complete, they do not matter on `{ζ > 0}`.
Where `ζ = 0` the only requirement is on the starting point: a lifetime that is almost surely
positive is a separate hypothesis. -/
def IsManifoldSemimartingaleBefore (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → S) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ n, IsManifoldSemimartingale I 𝓕 P (stoppedProcess X (σ n))

/-- [kallenberg2021], before Theorem 35.1 and formula (2) of Chapter 35: `V` is a version of the
covariation process `b[X]`, also written `∫ b(dX, dX)`, of a semimartingale `X` in `S` and a
bilinear form `b`. It is adapted and, almost surely, continuous, of locally finite variation and `0`
at time `0`. Whenever `k b = ∑_i a_i (df_i ⊗ dg_i)` is a finite sum, with smooth functions
`k, a_i, f_i, g_i`, it satisfies `k(X) · V = ∑_i a_i(X) · [f_i(X), g_i(X)]`.

For `k = 1` this is the formula of the book. The function `k` allows for functions with small
support, for which `k b` has such a representation by means of one chart; so nothing depends on the
global representation of Lemma A7.2. The formula is required for all representations: that some `V`
satisfies all of them, and that it is unique, is the content of Theorem 35.1 and is not assumed. -/
structure IsManifoldCovariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S)
    (b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (V : ℝ≥0 → Ω → ℝ) : Prop where
  isManifoldSemimartingale : IsManifoldSemimartingale I 𝓕 P X
  adapted : Adapted 𝓕 V
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω
  zero : ∀ᵐ ω ∂P, V 0 ω = 0
  hasLocallyFiniteVariation : HasLocallyFiniteVariation P V
  integral_eq : ∀ (N : ℕ) (k : C^∞⟮I, S; ℝ⟯) (a f g : Fin N → C^∞⟮I, S; ℝ⟯) (C : Fin N → ℝ≥0 → Ω → ℝ),
    (∀ (x : S) (u v : TangentSpace I x), k x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)) →
      (∀ i, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω)) (fun t ω ↦ g i (X t ω)) (C i)) →
        Indistinguishable P (finiteVariationIntegral (fun t ω ↦ k (X t ω)) V)
          fun t ω ↦ ∑ i, finiteVariationIntegral (fun t ω ↦ a i (X t ω)) (C i) t ω

/-- [kallenberg2021], formula (3) of Chapter 35: `Z` is a version of the integral `⟨α, X⟩` of the
form `α` along the semimartingale `X` in `S`. It is a real continuous semimartingale, `0` at time
`0`. Whenever `k α = ∑_i a_i dh_i` is a finite sum, with smooth functions `k, a_i, h_i`, it
satisfies `∫ k(X) ∘ dZ = ∑_i ∫ a_i(X) ∘ d(h_i(X))`, where the integrals are those of Fisk and
Stratonovich. For `k = 1` this is the formula of the book. As for `IsManifoldCovariation`, the
formula is required for all representations; that some `Z` satisfies all of them is Theorem 35.2
(i). -/
structure IsManifoldStratonovichIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S) (α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ)
    (Z : ℝ≥0 → Ω → ℝ) : Prop where
  isManifoldSemimartingale : IsManifoldSemimartingale I 𝓕 P X
  isContinuousSemimartingale : IsContinuousSemimartingale 𝓕 P Z
  zero : ∀ᵐ ω ∂P, Z 0 ω = 0
  integral_eq : ∀ (N : ℕ) (k : C^∞⟮I, S; ℝ⟯) (a h : Fin N → C^∞⟮I, S; ℝ⟯) (J : Fin N → ℝ≥0 → Ω → ℝ),
    (∀ (x : S) (u : TangentSpace I x), k x * α x u = ∑ i, a i x * mvfderiv I (h i) x u) →
      (∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) →
        IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ k (X t ω)) fun t ω ↦ ∑ i, J i t ω

end Semimartingales

/-! ### Definitions: martingales for a connection -/

section Martingales

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], formula (5) of Chapter 35: `X` is a martingale in `S` for the connection `D`:
a semimartingale in `S` such that `f(X) - ½ ∇f[X]` is a continuous local martingale, for every
smooth function `f`. For `S = ℝ^n` with the flat connection these are the continuous local
martingales. -/
structure IsConnectionMartingale [IsManifold I ∞ S] (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → S) :
    Prop where
  isManifoldSemimartingale : IsManifoldSemimartingale I 𝓕 P X
  exists_covariation : ∀ f : C^∞⟮I, S; ℝ⟯, ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V ∧
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) - V t ω / 2

/-- `X` is a martingale for the connection `D` on `[0, ζ)`: for some optional times `σ n` announcing
`ζ`, every `X^{σ n}` is a martingale for `D`. -/
def IsConnectionMartingaleBefore [IsManifold I ∞ S] (D : HessianConnection I S) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0)
    (X : ℝ≥0 → Ω → S) : Prop :=
  ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsAnnouncedBy 𝓕 P ζ σ ∧ ∀ n, IsConnectionMartingale D 𝓕 P (stoppedProcess X (σ n))

end Martingales

end MeasureTheory
