/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DefinitionsLieDerivatives
public import Kallenberg.Internal.StochasticGeometry.CoordinateForms
public import Kallenberg.Internal.StochasticGeometry.FieldOperators
public import Kallenberg.Internal.StochasticGeometry.FiniteFormSums
public import Kallenberg.Internal.StochasticGeometry.FormDerivatives
public import Kallenberg.Internal.StochasticGeometry.LocalFlows

/-! # Vector fields, forms and Lie derivatives on a manifold

[kallenberg2021], A7.1 to A7.5. -/

@[expose] public section

open Filter Manifold MeasureTheory
open scoped Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg

/-! ### Lemma A7.1: tangent vectors as differential operators -/

section VectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- [kallenberg2021], Lemma A7.1. Let `u` be any map from the smooth functions on `S` to the smooth
functions on `S`. The following conditions are equivalent.
* First three conditions, for (i): `u` is a smooth vector field `V`, that is, `u f = df(V)`, and `V`
  is then unique; in all local coordinates `z` it has the form `u f = ∑ i, c i ∂_i f`, where the
  functions `c i` are smooth on the domain of `z` and do not depend on `f`; at every point `x` it
  has this form in some local coordinates around `x`, with numbers `c i` that do not depend on `f`.
* Fourth condition, for (ii): `u` is linear and `u f² = 2 f (u f)`.
* Last two conditions, for (iii): `u (φ ∘ f) = ∑ i, (∂_i φ ∘ f) u f^i` for all smooth
  `f = (f^1, …, f^n)` and `φ`, for every `n`, including `n = 0`; the same for `n = 2` only, which
  contains the case `n = 1`. The number `n` in (iii) need not be the dimension of `S`. -/
theorem smoothOperator_tfae_vectorField [BoundarylessManifold I S] (u : C^∞⟮I, S; ℝ⟯ → C^∞⟮I, S; ℝ⟯) :
    List.TFAE [
      ∃! V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u f x = mvfderiv I f x (V x),
      ∀ (n : ℕ) (z : LocalCoordinates I S n), ∃ c : Fin n → S → ℝ, (∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (c i) z.source) ∧
        ∀ (f : C^∞⟮I, S; ℝ⟯), ∀ x ∈ z.source, u f x = ∑ i, c i x * z.coordDeriv i f x,
      ∀ x : S, ∃ (n : ℕ) (z : LocalCoordinates I S n), x ∈ z.source ∧ ∃ c : Fin n → ℝ, ∀ f : C^∞⟮I, S; ℝ⟯, u f x = ∑ i, c i * z.coordDeriv i f x,
      IsLinearMap ℝ u ∧ ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), u (f * f) x = 2 * f x * u f x,
      ∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : Fin n → C^∞⟮I, S; ℝ⟯) (x : S),
        u (smoothComp φ hφ f) x = ∑ i, partialDeriv i φ (fun k ↦ f k x) * u (f i) x,
      ∀ (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (f : Fin 2 → C^∞⟮I, S; ℝ⟯) (x : S),
        u (smoothComp φ hφ f) x = ∑ i, partialDeriv i φ (fun k ↦ f k x) * u (f i) x] := by
  exact Kallenberg.Internal.StochasticGeometry.smoothOperator_tfae_vectorField u

omit [FiniteDimensional ℝ E] in
/-- [kallenberg2021], Lemma A7.1, the identification of a tangent vector `u` at `x` with its
coordinates `(u^1, …, u^n)`: in local coordinates `z` around `x`, `u f = ∑ i, u^i ∂_i f` for every
smooth function `f`, with `u^i = dz^i(u)`, and these are the only numbers with this property. -/
theorem mvfderiv_apply_eq_sum_coordDeriv_and_unique {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (u : TangentSpace I x) :
    (∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x u = ∑ i, mvfderiv I (fun y ↦ z y i) x u * z.coordDeriv i f x) ∧
      ∀ c : Fin n → ℝ, (∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x u = ∑ i, c i * z.coordDeriv i f x) → ∀ i, c i = mvfderiv I (fun y ↦ z y i) x u := by
  exact Kallenberg.Internal.StochasticGeometry.mvfderiv_apply_eq_sum_coordDeriv_and_unique z hx u

end VectorFields

/-! ### Lemma A7.2: forms as finite sums -/

section FiniteSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In the setting of [kallenberg2021], Lemma A7.2, there are finitely many smooth functions
`f^1, …, f^N` on `S` that serve for every smooth one-form and every smooth bilinear form. Every
smooth one-form is a sum `∑ i, a_i df^i`, and every smooth bilinear form is a sum
`∑ i, ∑ j, c_{ij} df^i ⊗ df^j`, with smooth coefficients `a_i` and `c_{ij}` on `S`. The same
functions `f^i` serve in both tensor factors. All functions are defined on the whole of `S`. It is
not needed that `S` be compact. -/
theorem exists_forall_form_eq_sum_mvfderiv : ∃ (N : ℕ) (f : Fin N → C^∞⟮I, S; ℝ⟯),
    (∀ α : SmoothOneForm I S, ∃ a : Fin N → C^∞⟮I, S; ℝ⟯, ∀ x, α x = ∑ i, a i x • mvfderiv I (f i) x) ∧
      ∀ b : SmoothBilinearForm I S, ∃ c : Fin N → Fin N → C^∞⟮I, S; ℝ⟯,
        ∀ x, b x = ∑ i, ∑ j, c i j x • tensorForm I (fun y ↦ mvfderiv I (f i) y) (fun y ↦ mvfderiv I (f j) y) x := by
  exact Kallenberg.Internal.StochasticGeometry.exists_forall_form_eq_sum_mvfderiv I S

end FiniteSums

/-! ### Lemma A7.3: forms in local coordinates -/

section CoordinateForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- [kallenberg2021], Lemma A7.3 (i): `f dg = ∑ i, f (∂_i g) dz^i` on the domain of the local
coordinates `z`. The function `f` is arbitrary, and `g` need only be differentiable at the point. -/
theorem smul_mvfderiv_eq_sum_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (f : S → ℝ) {g : S → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x) :
    f x • mvfderiv I g x = ∑ i, (f x * z.coordDeriv i g x) • mvfderiv I (fun y ↦ z y i) x := by
  exact Kallenberg.Internal.StochasticGeometry.smul_mvfderiv_eq_sum_coordDeriv z hx f hg

/-- [kallenberg2021], Lemma A7.3 (ii): `f (dg ⊗ dh) = ∑ i, ∑ j, f (∂_i g) (∂_j h) (dz^i ⊗ dz^j)` on
the domain of the local coordinates `z`. The function `f` is arbitrary, and `g` and `h` need only be
differentiable at the point. -/
theorem smul_tensorForm_mvfderiv_eq_sum_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (f : S → ℝ) {g h : S → ℝ} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    f x • tensorForm I (fun y ↦ mvfderiv I g y) (fun y ↦ mvfderiv I h y) x =
      ∑ i, ∑ j, (f x * z.coordDeriv i g x * z.coordDeriv j h x) •
        tensorForm I (fun y ↦ mvfderiv I (fun w ↦ z w i) y) (fun y ↦ mvfderiv I (fun w ↦ z w j) y) x := by
  exact Kallenberg.Internal.StochasticGeometry.smul_tensorForm_mvfderiv_eq_sum_coordDeriv z hx f hg hh

end CoordinateForms

/-! ### Theorem A7.4: Lie derivatives -/

section Flows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Check of `IsLocalFlowAt`: a smooth vector field on a finite-dimensional smooth manifold without
boundary has a flow near every point. So the conditions of `IsLieDerivativeOneForm` and
`IsLieDerivativeBilinearForm`, on all flows of the field, are not empty. -/
theorem exists_isLocalFlowAt [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) :
    ∃ F : ℝ → S → S, IsLocalFlowAt (fun y ↦ u y) x F := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isLocalFlowAt u x

/-- Check of `IsLocalFlowAt`: on a normed space, the translations `y ↦ y + t c` are the flow of the
constant field `c`. -/
theorem isLocalFlowAt_add_smul (c x : E) : IsLocalFlowAt (I := 𝓘(ℝ, E)) (fun _ : E ↦ c) x fun t y ↦ y + t • c := by
  exact Kallenberg.Internal.StochasticGeometry.isLocalFlowAt_add_smul c x

/-- [kallenberg2021], Theorem A7.4 (i): the Lie derivative of a function `f` along `u` is
`𝓛_u f = u f`: if `F` is a flow of `u` near `x` and `f` is differentiable at `x`, then `f (F t x)`
has the derivative `df(u)` at `t = 0`. -/
theorem IsLocalFlowAt.hasDerivAt_comp {u : ∀ y : S, TangentSpace I y} {x : S} {F : ℝ → S → S} (hF : IsLocalFlowAt u x F) {f : S → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    HasDerivAt (fun t ↦ f (F t x)) (mvfderiv I f x (u x)) 0 := by
  exact Kallenberg.Internal.StochasticGeometry.IsLocalFlowAt_hasDerivAt_comp hF hf

/-- [kallenberg2021], Theorem A7.4 (ii): the Lie derivative of a vector field `v` along `u` is the
bracket `𝓛_u v = [u, v]`, and this is the commutator `u v - v u`. The first part says that `[u, v]`
at `x` is the derivative at `t = 0` of the pull-back of `v` by a flow `F t` of `u`, that is, of the
vectors `(d(F t))⁻¹ v(F t x)` at `x`. The second part is `[u, v] f = u (v f) - v (u f)` for every
smooth function `f`. -/
theorem hasDerivAt_mpullback_mlieBracket_and_commutator [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] (u v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S) :
    (∀ F : ℝ → S → S, IsLocalFlowAt (fun y ↦ u y) x F →
      HasDerivAt (fun t ↦ VectorField.mpullback I I (F t) (fun y ↦ v y) x) (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) 0) ∧
      ∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) =
        mvfderiv I (fun y ↦ mvfderiv I f y (v y)) x (u x) - mvfderiv I (fun y ↦ mvfderiv I f y (u y)) x (v x) := by
  exact Kallenberg.Internal.StochasticGeometry.hasDerivAt_mpullback_mlieBracket_and_commutator u v x

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]

/-- [kallenberg2021], Theorem A7.4 (iii): a smooth form `α` has a Lie derivative along a smooth
vector field `u`, which is again a smooth form, and the Lie derivative is the only form `β` with
`⟨β, v⟩ = u ⟨α, v⟩ - ⟨α, [u, v]⟩` for every smooth vector field `v`. By (i) and (ii) the right-hand
side is `𝓛_u ⟨α, v⟩ - ⟨α, 𝓛_u v⟩`. -/
theorem exists_isLieDerivativeOneForm_and_iff (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (α : SmoothOneForm I S) :
    (∃ β : SmoothOneForm I S, IsLieDerivativeOneForm (fun x ↦ u x) (fun x ↦ α x) fun x ↦ β x) ∧
      ∀ β : ∀ x : S, TangentSpace I x →L[ℝ] ℝ, IsLieDerivativeOneForm (fun x ↦ u x) (fun x ↦ α x) β ↔
        ∀ (v : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S),
          β x (v x) = mvfderiv I (fun y ↦ α y (v y)) x (u x) - α x (VectorField.mlieBracket I (fun y ↦ u y) (fun y ↦ v y) x) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isLieDerivativeOneForm_and_iff u α

/-- [kallenberg2021], Theorem A7.4 (iv): a smooth bilinear form `b` has a Lie derivative along a
smooth vector field `u`, which is again a smooth bilinear form, and the Lie derivative is the only
bilinear form `β` with `β(v, w) = u (b(v, w)) - b([u, v], w) - b(v, [u, w])` for all smooth vector
fields `v` and `w`. The right-hand side is the number `lieDerivativeBilinearForm u b v w x`; by (i)
and (ii) it is `𝓛_u (b(v, w)) - b(𝓛_u v, w) - b(v, 𝓛_u w)`. -/
theorem exists_isLieDerivativeBilinearForm_and_iff (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S) :
    (∃ β : SmoothBilinearForm I S, IsLieDerivativeBilinearForm (fun x ↦ u x) (fun x ↦ b x) fun x ↦ β x) ∧
      ∀ β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ, IsLieDerivativeBilinearForm (fun x ↦ u x) (fun x ↦ b x) β ↔
        ∀ (v w : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (x : S), β x (v x) (w x) = lieDerivativeBilinearForm (fun y ↦ u y) (fun y ↦ b y) (fun y ↦ v y) (fun y ↦ w y) x := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isLieDerivativeBilinearForm_and_iff u b

/-- Check of `IsLieDerivativeOneForm`: the Lie derivative commutes with the differential:
`𝓛_u (df) = d(u f)`. -/
theorem isLieDerivativeOneForm_mvfderiv (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (f : C^∞⟮I, S; ℝ⟯) :
    IsLieDerivativeOneForm (fun x ↦ u x) (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I (fun y ↦ mvfderiv I f y (u y)) x := by
  exact Kallenberg.Internal.StochasticGeometry.isLieDerivativeOneForm_mvfderiv u f

/-! ### Corollary A7.5: transformation rule -/

/-- [kallenberg2021], Corollary A7.5: `𝓛_{f u} b = f 𝓛_u b + df ⊗ b(u, ·) + b(·, u) ⊗ df`, an
equality of bilinear forms: if `β` is the Lie derivative of `b` along `u`, then the right-hand side,
with `β` for `𝓛_u b`, is the Lie derivative of `b` along `f u`, and it is the only one. The equality
is written at all pairs of tangent vectors `(v, w)`, where the last two terms are `df(v) b(u, w)`
and `b(v, u) df(w)`. For the numbers `lieDerivativeBilinearForm` this is
`Kallenberg.lieDerivativeBilinearForm_smul`. -/
theorem IsLieDerivativeBilinearForm.smul_iff (f : C^∞⟮I, S; ℝ⟯) (u : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (b : SmoothBilinearForm I S)
    {β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : IsLieDerivativeBilinearForm (fun x ↦ u x) (fun x ↦ b x) β)
    (β' : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    IsLieDerivativeBilinearForm (fun x ↦ f x • u x) (fun x ↦ b x) β' ↔
      ∀ (x : S) (v w : TangentSpace I x), β' x v w = f x * β x v w + mvfderiv I f x v * b x (u x) w + b x v (u x) * mvfderiv I f x w := by
  exact Kallenberg.Internal.StochasticGeometry.IsLieDerivativeBilinearForm_smul_iff f u b hβ β'

end Flows

end Kallenberg
