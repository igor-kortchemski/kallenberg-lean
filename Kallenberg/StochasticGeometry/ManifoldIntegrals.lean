/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.BracketAlgebra
public import Kallenberg.Internal.StochasticGeometry.BracketAssignment
public import Kallenberg.Internal.StochasticGeometry.BracketMonotone
public import Kallenberg.Internal.StochasticGeometry.BracketPullback
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticGeometry.FiskStopping
public import Kallenberg.Internal.StochasticGeometry.FormAssignment
public import Kallenberg.Internal.StochasticGeometry.FormBracket
public import Kallenberg.Internal.StochasticGeometry.FormRules
public import Kallenberg.Internal.StochasticGeometry.FormVersions
public import Kallenberg.Internal.StochasticGeometry.IntegralOrder
public import Kallenberg.Internal.StochasticGeometry.LinearForms
public import Kallenberg.Internal.StochasticGeometry.NonlinearExample
public import Kallenberg.Internal.StochasticGeometry.PathwiseBracket
public import Kallenberg.Internal.StochasticGeometry.PositiveMatrix

/-! # Covariation and Stratonovich integrals of forms along a semimartingale

[kallenberg2021], 35.1, 35.2. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### Definitions: assignments of versions to all forms -/

namespace Kallenberg

/-! ### 35.1: the covariation process of a bilinear form -/

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.1, existence: for a semimartingale `X` in `S` and any smooth
bilinear form `b`, the covariation process `b[X]` exists, and two versions of it are equal almost
surely, at all times together. A process is a version iff it is adapted and equal to a version
almost surely, at all times together. -/
theorem exists_isManifoldCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (b : SmoothBilinearForm I S) :
    (∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X b V) ∧
      ∀ V V' : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X b V →
        (IsManifoldCovariation I 𝓕 P X b V' ↔ Adapted 𝓕 V' ∧ Indistinguishable P V' V) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isManifoldCovariation_and_unique h𝓕 hX b

/-- [kallenberg2021], formula (2) of Chapter 35: if `b = ∑_i a_i (df_i ⊗ dg_i)`, then
`b[X] = ∑_i a_i(X) · [f_i(X), g_i(X)]`. The covariations `C i = [f_i(X), g_i(X)]` exist. As the left
side does not depend on the representation of `b`, neither does the right side. -/
theorem isManifoldCovariation_iff_of_eq_sum (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {b : SmoothBilinearForm I S} {N : ℕ} {a f g : Fin N → C^∞⟮I, S; ℝ⟯}
    (hb : ∀ (x : S) (u v : TangentSpace I x), b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)) :
    (∀ i, ∃ C, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω)) (fun t ω ↦ g i (X t ω)) C) ∧
      ∀ C : Fin N → ℝ≥0 → Ω → ℝ, (∀ i, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω)) (fun t ω ↦ g i (X t ω)) (C i)) →
        ∀ V, IsManifoldCovariation I 𝓕 P X b V ↔
          Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_iff_of_eq_sum h𝓕 hX hb

/-- [kallenberg2021], Theorem 35.1, linearity: `(c b + c' b')[X] = c b[X] + c' b'[X]`, for real
numbers `c` and `c'`. -/
theorem isManifoldCovariation_smul_add_smul (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {b b' : SmoothBilinearForm I S} {V V' : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (hV' : IsManifoldCovariation I 𝓕 P X b' V') (c c' : ℝ) :
    IsManifoldCovariation I 𝓕 P X (c • b + c' • b') fun t ω ↦ c * V t ω + c' * V' t ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_smul_add_smul h𝓕 hV hV' c c'

/-- [kallenberg2021], Theorem 35.1 (i): `(df ⊗ dg)[X] = [f(X), g(X)]`: the two sides have the same
versions. -/
theorem isManifoldCovariation_tensorForm_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (f g : C^∞⟮I, S; ℝ⟯) (V : ℝ≥0 → Ω → ℝ) :
    IsManifoldCovariation I 𝓕 P X (tensorForm I (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I g x) V ↔
      IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) V := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_tensorForm_iff h𝓕 hX f g V

/-- [kallenberg2021], Theorem 35.1 (ii): `(f b)[X] = f(X) · b[X]`, a Stieltjes integral along the
path, for almost every `ω`. Here `V = b[X]`. -/
theorem isManifoldCovariation_smul_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {b : SmoothBilinearForm I S} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (f : C^∞⟮I, S; ℝ⟯) (W : ℝ≥0 → Ω → ℝ) :
    IsManifoldCovariation I 𝓕 P X (fun x ↦ f x • b x) W ↔
      Adapted 𝓕 W ∧ Indistinguishable P W (finiteVariationIntegral (fun t ω ↦ f (X t ω)) V) := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_smul_iff h𝓕 hV f W

/-- [kallenberg2021], Theorem 35.1 (iii): for a smooth map `φ : S → S'` and a bilinear form `b` on
`S'`, the process `φ(X)` is a semimartingale in `S'` and `(φ^{*2} b)[X] = b[φ(X)]`: the two sides
have the same versions. -/
theorem isManifoldCovariation_pullback_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S'] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (φ : C^∞⟮I, S; I', S'⟯) :
    IsManifoldSemimartingale I' 𝓕 P (fun t ω ↦ φ (X t ω)) ∧ ∀ (b : SmoothBilinearForm I' S') (V : ℝ≥0 → Ω → ℝ),
      IsManifoldCovariation I 𝓕 P X (pullbackBilinearForm I I' φ b) V ↔ IsManifoldCovariation I' 𝓕 P (fun t ω ↦ φ (X t ω)) b V := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_pullback_iff h𝓕 hX φ

/-- [kallenberg2021], Theorem 35.1 (iv): if `b` is non-negative definite, then `b[X]` is almost
surely nondecreasing. It is not needed that `b` is symmetric: the antisymmetric part of a form has
covariation `0`. -/
theorem IsManifoldCovariation.ae_monotone (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {b : SmoothBilinearForm I S} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (hb : ∀ (x : S) (u : TangentSpace I x), 0 ≤ b x u u) : ∀ᵐ ω ∂P, Monotone fun t ↦ V t ω := by
  exact Kallenberg.Internal.StochasticGeometry.IsManifoldCovariation_ae_monotone h𝓕 hV hb

/-- [kallenberg2021], Theorem 35.1, last sentence: the map `b ↦ b[X]` is determined almost surely by
(i), (ii) and its linearity. A map `B` from bilinear forms to processes of locally finite variation
is additive and satisfies (i) and (ii) iff `B(b)` is a version of `b[X]` for every `b`. So two such
maps agree almost surely, at all times together, for each `b`. -/
theorem isCovariationAssignment_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (B : SmoothBilinearForm I S → ℝ≥0 → Ω → ℝ) :
    IsCovariationAssignment I 𝓕 P X B ↔ ∀ b : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P X b (B b) := by
  exact Kallenberg.Internal.StochasticGeometry.isCovariationAssignment_iff h𝓕 hX B

/-- [kallenberg2021], Theorem 35.1, with one null set for all forms and functions: there are
versions `B(b)` of `b[X]`, for all smooth bilinear forms `b` together, such that `B` is linear for
every `ω` and all times, and such that almost surely, for all `f` and `b` together,
`B(f b) = f(X) · B(b)`, and `B(b)` is nondecreasing if `b` is non-negative definite. For given `f`
and `g`, (i) holds for this `B` up to a null set, by `isManifoldCovariation_tensorForm_iff`. It is
not stated outside one null set, since `[f(X), g(X)]` is itself defined up to a null set that
depends on `f` and `g`. -/
theorem exists_linearMap_isManifoldCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    ∃ B : SmoothBilinearForm I S →ₗ[ℝ] (ℝ≥0 → Ω → ℝ), (∀ b : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P X b (B b)) ∧
      ∀ᵐ ω ∂P, (∀ (f : C^∞⟮I, S; ℝ⟯) (b b' : SmoothBilinearForm I S), (∀ x, b' x = f x • b x) →
          ∀ t, B b' t ω = finiteVariationIntegral (fun s ω ↦ f (X s ω)) (B b) t ω) ∧
        ∀ b : SmoothBilinearForm I S, (∀ (x : S) (u : TangentSpace I x), 0 ≤ b x u u) → Monotone fun t ↦ B b t ω := by
  exact Kallenberg.Internal.StochasticGeometry.exists_linearMap_isManifoldCovariation h𝓕 hX

end Covariation

/-- Linearity cannot be omitted in the last sentence of [kallenberg2021], Theorem 35.1: some map `B`
from the bilinear forms on `ℝ²` to processes of locally finite variation satisfies (i) and (ii), but
`B(b)` is not a version of `b[X]` for some `b`. Let `X` be the constant process `0` in `ℝ²`, so that
`b[X] = 0`, and let `B(b)_t` be `t` times the first diagonal entry of the matrix of `b` at `0` if
this matrix is invertible, and `0` otherwise. For `df ⊗ dg` the matrix has rank at most one. -/
theorem exists_tensor_smul_not_isManifoldCovariation : ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → Fin 2 → ℝ) (B : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ) → ℝ≥0 → Ω → ℝ),
    IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsManifoldSemimartingale 𝓘(ℝ, Fin 2 → ℝ) 𝓕 P X ∧
      (∀ b, Adapted 𝓕 (B b) ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ B b t ω) ∧ (∀ᵐ ω ∂P, B b 0 ω = 0) ∧ HasLocallyFiniteVariation P (B b)) ∧
      (∀ (f g : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯) (b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)),
        (∀ x, b x = tensorForm 𝓘(ℝ, Fin 2 → ℝ) (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) f x) (fun x ↦ mvfderiv 𝓘(ℝ, Fin 2 → ℝ) g x) x) →
          IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) (B b)) ∧
      (∀ (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; ℝ⟯) (b b' : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ)), (∀ x, b' x = f x • b x) →
        Indistinguishable P (B b') (finiteVariationIntegral (fun t ω ↦ f (X t ω)) (B b))) ∧
      ∃ b : SmoothBilinearForm 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ), ¬ IsManifoldCovariation 𝓘(ℝ, Fin 2 → ℝ) 𝓕 P X b (B b) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_tensor_smul_not_isManifoldCovariation

/-! ### 35.2: the integral of a form along a semimartingale -/

section FormIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.2 (i): if `∑_i a_i dh_i = ∑_j a'_j dh'_j`, then
`∑_i ∫ a_i(X) ∘ d(h_i(X)) = ∑_j ∫ a'_j(X) ∘ d(h'_j(X))` almost surely, at all times together. The
Fisk–Stratonovich integrals of both sides exist, by the first part. This does not use
`IsManifoldStratonovichIntegral`. -/
theorem indistinguishable_sum_stratonovichIntegral_of_sum_eq (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    (∀ a h : C^∞⟮I, S; ℝ⟯, ∃ J, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h (X t ω)) (fun t ω ↦ a (X t ω)) J) ∧
      ∀ (N N' : ℕ) (a h : Fin N → C^∞⟮I, S; ℝ⟯) (a' h' : Fin N' → C^∞⟮I, S; ℝ⟯),
        (∀ (x : S) (u : TangentSpace I x), ∑ i, a i x * mvfderiv I (h i) x u = ∑ j, a' j x * mvfderiv I (h' j) x u) →
        ∀ (J : Fin N → ℝ≥0 → Ω → ℝ) (J' : Fin N' → ℝ≥0 → Ω → ℝ),
          (∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) →
          (∀ j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h' j (X t ω)) (fun t ω ↦ a' j (X t ω)) (J' j)) →
            Indistinguishable P (fun t ω ↦ ∑ i, J i t ω) fun t ω ↦ ∑ j, J' j t ω := by
  exact Kallenberg.Internal.StochasticGeometry.indistinguishable_sum_stratonovichIntegral_of_sum_eq h𝓕 hX

/-- [kallenberg2021], formula (3) of Chapter 35: for a semimartingale `X` in `S` and any smooth form
`α`, the integral `⟨α, X⟩` exists, and two versions of it are equal almost surely, at all times
together. A process is a version iff it is adapted and equal to a version almost surely, at all
times together. -/
theorem exists_isManifoldStratonovichIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (α : SmoothOneForm I S) :
    (∃ Z : ℝ≥0 → Ω → ℝ, IsManifoldStratonovichIntegral I 𝓕 P X α Z) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsManifoldStratonovichIntegral I 𝓕 P X α Z →
        (IsManifoldStratonovichIntegral I 𝓕 P X α Z' ↔ Adapted 𝓕 Z' ∧ Indistinguishable P Z' Z) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_isManifoldStratonovichIntegral_and_unique h𝓕 hX α

/-- [kallenberg2021], formula (3) of Chapter 35: if `α = ∑_i a_i dh_i`, then
`⟨α, X⟩ = ∑_i ∫ a_i(X) ∘ d(h_i(X))`, whatever the representation. -/
theorem isManifoldStratonovichIntegral_iff_of_eq_sum (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {α : SmoothOneForm I S} {N : ℕ} {a h : Fin N → C^∞⟮I, S; ℝ⟯} (hα : ∀ (x : S) (u : TangentSpace I x), α x u = ∑ i, a i x * mvfderiv I (h i) x u)
    {J : Fin N → ℝ≥0 → Ω → ℝ} (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) (Z : ℝ≥0 → Ω → ℝ) :
    IsManifoldStratonovichIntegral I 𝓕 P X α Z ↔ Adapted 𝓕 Z ∧ Indistinguishable P Z fun t ω ↦ ∑ i, J i t ω := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldStratonovichIntegral_iff_of_eq_sum h𝓕 hX hα hJ Z

/-- [kallenberg2021], Theorem 35.2 (ii): `⟨df, X⟩_t = f(X_t) - f(X_0)`. -/
theorem isManifoldStratonovichIntegral_mvfderiv (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (f : C^∞⟮I, S; ℝ⟯) : IsManifoldStratonovichIntegral I 𝓕 P X (fun x ↦ mvfderiv I f x) fun t ω ↦ f (X t ω) - f (X 0 ω) := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldStratonovichIntegral_mvfderiv h𝓕 hX f

/-- [kallenberg2021], Theorem 35.2 (iii): `⟨f α, X⟩ = ∫ f(X) ∘ d⟨α, X⟩`: the two sides have the same
versions. Here `Z = ⟨α, X⟩`. -/
theorem isManifoldStratonovichIntegral_smul_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : SmoothOneForm I S} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (f : C^∞⟮I, S; ℝ⟯) (W : ℝ≥0 → Ω → ℝ) :
    IsManifoldStratonovichIntegral I 𝓕 P X (fun x ↦ f x • α x) W ↔ IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ f (X t ω)) W := by
  exact Kallenberg.Internal.StochasticGeometry.isManifoldStratonovichIntegral_smul_iff h𝓕 hZ f W

/-- [kallenberg2021], Theorem 35.2 (iv): `[⟨α, X⟩, ⟨β, X⟩] = (α ⊗ β)[X]`: the two sides have the
same versions. Here `Z = ⟨α, X⟩` and `W = ⟨β, X⟩`. -/
theorem isSemimartingaleCovariation_iff_isManifoldCovariation_tensorForm (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α β : SmoothOneForm I S}
    {Z W : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hW : IsManifoldStratonovichIntegral I 𝓕 P X β W) (V : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariation 𝓕 P Z W V ↔ IsManifoldCovariation I 𝓕 P X (tensorForm I α β) V := by
  exact Kallenberg.Internal.StochasticGeometry.isSemimartingaleCovariation_iff_isManifoldCovariation_tensorForm h𝓕 hZ hW V

/-- Uniqueness for [kallenberg2021], Theorem 35.2: a map `L` from forms to processes is additive and
satisfies (ii) and (iii) iff `L(α)` is a version of `⟨α, X⟩` for every `α`. So two such maps agree
almost surely, at all times together, for each `α`. In particular `⟨α, X⟩` depends linearly on `α`.
-/
theorem isFormIntegralAssignment_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (L : SmoothOneForm I S → ℝ≥0 → Ω → ℝ) :
    IsFormIntegralAssignment I 𝓕 P X L ↔ ∀ α : SmoothOneForm I S, IsManifoldStratonovichIntegral I 𝓕 P X α (L α) := by
  exact Kallenberg.Internal.StochasticGeometry.isFormIntegralAssignment_iff h𝓕 hX L

/-- The versions of `⟨α, X⟩` can be chosen for all smooth forms `α` together so that they depend
linearly on `α`, for every `ω` and all times. The equalities (ii), (iii) and (iv) of
[kallenberg2021], Theorem 35.2, still hold up to a null set that depends on the forms and functions,
since stochastic integrals are only defined up to a null set. -/
theorem exists_linearMap_isManifoldStratonovichIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    ∃ L : SmoothOneForm I S →ₗ[ℝ] (ℝ≥0 → Ω → ℝ), ∀ α : SmoothOneForm I S, IsManifoldStratonovichIntegral I 𝓕 P X α (L α) := by
  exact Kallenberg.Internal.StochasticGeometry.exists_linearMap_isManifoldStratonovichIntegral h𝓕 hX

end FormIntegral

end Kallenberg
