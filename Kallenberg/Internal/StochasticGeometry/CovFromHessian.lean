/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticGeometry.ChristoffelForm
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
import Kallenberg.Internal.StochasticGeometry.GermHessian
import Kallenberg.Internal.StochasticGeometry.KoszulSymbols
-- opened for the private lemma `frame_contMDiffAt`
import all Kallenberg.Internal.StochasticGeometry.FrameComponents
-- opened for the private lemma `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian
-- opened for the private lemma `contMDiffOn_coord`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
-- opened for the private lemmas `contMDiffOn_coordDeriv` and `mlieBracket_coordVector`
import all Kallenberg.Internal.StochasticGeometry.KoszulSymbols

/-! # Auxiliary results: Reconstructing covariant derivatives

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable [IsManifold I ∞ S]

/-- The derivative of a smooth function along a differentiable vector field is differentiable. -/
theorem CovFromHessian.mdifferentiableAt_apply {f : S → ℝ} {V : ∀ y : S, TangentSpace I y} {x : S} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ mvfderiv I f y (V y)) x := by
  have h1 : ContMDiffAt I.tangent 𝓘(ℝ, ℝ).tangent ∞ (tangentMap I 𝓘(ℝ, ℝ) f) (⟨x, V x⟩ : TangentBundle I S) :=
    ContMDiffAt.contMDiffAt_tangentMap (m := ∞) (n := ∞) hf (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℝ).tangent (fun y ↦ tangentMap I 𝓘(ℝ, ℝ) f (⟨y, V y⟩ : TangentBundle I S)) x :=
    MDifferentiableAt.comp x (h1.mdifferentiableAt (by simp)) hV
  exact MDifferentiableAt.comp x ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ)).contMDiffAt.mdifferentiableAt (by simp)) h2

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem CovFromHessian.contMDiffAt_apply {f : S → ℝ} {V : ∀ y : S, TangentSpace I y} {x : S} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (hV : ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv I f y (V y)) x := by
  have h1 : ContMDiffAt I.tangent 𝓘(ℝ, ℝ).tangent ∞ (tangentMap I 𝓘(ℝ, ℝ) f) (⟨x, V x⟩ : TangentBundle I S) :=
    ContMDiffAt.contMDiffAt_tangentMap (m := ∞) (n := ∞) hf (by simp)
  have h2 : ContMDiffAt I 𝓘(ℝ, ℝ).tangent ∞ (fun y ↦ tangentMap I 𝓘(ℝ, ℝ) f (⟨y, V y⟩ : TangentBundle I S)) x :=
    h1.comp x hV
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).contMDiffAt.comp x h2

omit [IsManifold I ∞ S] in
/-- The derivative of a function in terms of its partial derivatives: `df(u) = ∑_k ∂_k f dx^k(u)`.
-/
private lemma mvfderiv_eq_sum {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) {f : S → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (u : TangentSpace I x) :
    mvfderiv I f x u = ∑ k, z.coordDeriv k f x * mvfderiv I (fun y ↦ z y k) x u := by
  conv_lhs => rw [CoordinateFrame.expand z hx u, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, (mvfderiv_coordVector z hx k).2 f hf, smul_eq_mul, mul_comm]

/-- The covariant derivative of the vector field `V` at `x`, computed in the local coordinates `z`
with the symbols `Γ`: `D_u V = ∑_k (u(V x^k) + ∑_{i,j} Γ^k_{ij} dx^i(u) dx^j(V)) ∂_k`. -/
noncomputable def CovFromHessian.chartCov {n : ℕ} (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ)
    (V : ∀ y : S, TangentSpace I y) (x : S) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ∑ k, (mvfderiv I (fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x +
    ∑ i, ∑ j, (Γ k i j x * mvfderiv I (fun w ↦ z w j) x (V x)) • mvfderiv I (fun w ↦ z w i) x).smulRight (z.coordVector k x)

omit [IsManifold I ∞ S] in
/-- The value of `CovFromHessian.chartCov` at a tangent vector. -/
theorem CovFromHessian.chartCov_apply {n : ℕ} (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ)
    (V : ∀ y : S, TangentSpace I y) (x : S) (u : TangentSpace I x) :
    CovFromHessian.chartCov z Γ V x u = ∑ k, (mvfderiv I (fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x u +
      ∑ i, ∑ j, Γ k i j x * mvfderiv I (fun w ↦ z w j) x (V x) * mvfderiv I (fun w ↦ z w i) x u) • z.coordVector k x := by
  simp only [CovFromHessian.chartCov, sum_apply, ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul]

/-- The derivative of a smooth function `f` along `CovFromHessian.chartCov`:
`df(D_u V) = u(V f) - ∇f(u, V)`. The right-hand side does not depend on the coordinates. -/
theorem CovFromHessian.mvfderiv_chartCov (D : HessianConnection I S) {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ}
    (hΓ : z.IsChristoffelSymbol D.hessian Γ) {V : ∀ y : S, TangentSpace I y} {x : S} (hx : x ∈ z.source)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x) (f : C^∞⟮I, S; ℝ⟯) (u : TangentSpace I x) :
    mvfderiv I f x (CovFromHessian.chartCov z Γ V x u) = mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x u - D.hessian f x u (V x) := by
  have hs : z.source ∈ 𝓝 x := z.toOpenPartialHomeomorph.open_source.mem_nhds hx
  have hf : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℝ) f y := fun y ↦ f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hk : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℝ) (z.coordDeriv k f) x := fun k ↦
    ((contMDiffOn_coordDeriv z k f.contMDiff.contMDiffOn).contMDiffAt
      (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x := fun k ↦
    CovFromHessian.mdifferentiableAt_apply
      ((contMDiffOn_coord z k).contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)) hV
  have h1 : (fun y ↦ mvfderiv I f y (V y)) =ᶠ[𝓝 x]
      ∑ k, z.coordDeriv k f * fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y) := by
    filter_upwards [hs] with y hy
    rw [mvfderiv_eq_sum z hy (hf y), Finset.sum_apply]
    rfl
  have hsum : ∀ s : Finset (Fin n), MDifferentiableAt I 𝓘(ℝ, ℝ)
        (∑ k ∈ s, z.coordDeriv k f * fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x ∧
      mvfderiv I (∑ k ∈ s, z.coordDeriv k f * fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x u =
        ∑ k ∈ s, (z.coordDeriv k f x * mvfderiv I (fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x u +
          mvfderiv I (fun w ↦ z w k) x (V x) * mvfderiv I (z.coordDeriv k f) x u) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa using! mdifferentiableAt_const, ?_⟩
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨((hk a).mul (hc a)).add ih.1, ?_⟩
      rw [mvfderiv_add ((hk a).mul (hc a)) ih.1, add_apply, ih.2, mvfderiv_mul (hk a) (hc a)]
      rfl
  rw [mvfderiv_congr_of_eventuallyEq h1, (hsum Finset.univ).2, eq_sum_apply_coordVector z hx (D.hessian f x) u (V x),
    CovFromHessian.chartCov_apply, map_sum]
  have h2 : ∀ k, mvfderiv I (z.coordDeriv k f) x u = ∑ i, z.coordDeriv i (z.coordDeriv k f) x * mvfderiv I (fun w ↦ z w i) x u :=
    fun k ↦ mvfderiv_eq_sum z hx (hk k) u
  simp only [map_smul, (mvfderiv_coordVector z hx _).2 f (hf x), h2, hΓ.apply_coordVector f x hx, smul_eq_mul]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.mul_sum]
  have e1 : ∑ i, ∑ j, z.coordDeriv i (z.coordDeriv j f) x * (mvfderiv I (fun w ↦ z w i) x u * mvfderiv I (fun w ↦ z w j) x (V x)) =
      ∑ k, ∑ i, mvfderiv I (fun w ↦ z w k) x (V x) * (z.coordDeriv i (z.coordDeriv k f) x * mvfderiv I (fun w ↦ z w i) x u) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have e2 : ∑ i, ∑ j, ∑ k, Γ k i j x * z.coordDeriv k f x * (mvfderiv I (fun w ↦ z w i) x u * mvfderiv I (fun w ↦ z w j) x (V x)) =
      ∑ k, ∑ i, ∑ j, Γ k i j x * mvfderiv I (fun w ↦ z w j) x (V x) * mvfderiv I (fun w ↦ z w i) x u * z.coordDeriv k f x := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have e3 : ∑ k, mvfderiv I (fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x u * z.coordDeriv k f x =
      ∑ k, z.coordDeriv k f x * mvfderiv I (fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) x u :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e1, e2, e3]
  ring

omit [IsManifold I ∞ S] in
/-- The covariant derivatives of the coordinate vector fields: `D_{∂_i} ∂_j = ∑_k Γ^k_{ij} ∂_k`. -/
theorem CovFromHessian.chartCov_coordVector {n : ℕ} (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ) {x : S}
    (hx : x ∈ z.source) (i j : Fin n) :
    CovFromHessian.chartCov z Γ (z.coordVector j) x (z.coordVector i x) = ∑ k, Γ k i j x • z.coordVector k x := by
  rw [CovFromHessian.chartCov_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (fun y ↦ mvfderiv I (fun w ↦ z w k) y (z.coordVector j y)) =ᶠ[𝓝 x] fun _ ↦ if j = k then 1 else 0 := by
    filter_upwards [z.toOpenPartialHomeomorph.open_source.mem_nhds hx] with y hy
    exact (mvfderiv_coordVector z hy j).1 k
  rw [mvfderiv_congr_of_eventuallyEq h1, mvfderiv_const]
  simp [(mvfderiv_coordVector z hx _).1]

end Fields

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- The product of a smooth form and a smooth vector field is a smooth family of endomorphisms of
the tangent spaces. -/
private lemma contMDiffAt_smulRight {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ} {W : ∀ x : S, TangentSpace I x} {x₀ : S}
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x (α x)) x₀)
    (hW : ContMDiffAt I I.tangent ∞ (fun y ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) y (W y)) x₀) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x ((α x).smulRight (W x))) x₀ := by
  rw [Bundle.contMDiffAt_section] at hα hW ⊢
  have hx₀ : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have h := ((ContinuousLinearMap.smulRightL ℝ E E).contDiff.contMDiff.contMDiffAt.comp x₀ hα).clm_apply hW
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hx₀] with y hy
  ext v
  have h1 : (trivializationAt (E →L[ℝ] E) (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀ ⟨y, (α y).smulRight (W y)⟩).2 v =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt ℝ y hy
        (α y ((trivializationAt E (TangentSpace I) x₀).symm y v) • W y) := by
    rw [hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ y x₀ y ((α y).smulRight (W y)) v = _
    rw [ContinuousLinearMap.inCoordinates_eq hy hy]
    rfl
  have h2 : (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, α y⟩).2 v =
      α y ((trivializationAt E (TangentSpace I) x₀).symm y v) := by
    rw [hom_trivializationAt_apply]
    change ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Bundle.Trivial S ℝ) x₀ y x₀ y (α y) v = _
    rw [ContinuousLinearMap.inCoordinates_eq hy (by simp)]
    simp
  rw [h1, map_smul]
  change _ = (trivializationAt (E →L[ℝ] ℝ) (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, α y⟩).2 v •
    (trivializationAt E (TangentSpace I) x₀ ⟨y, W y⟩).2
  rw [h2]
  rfl

variable [T2Space S]

/-- The differential of a function that is smooth on an open set is a smooth form there. -/
private lemma contMDiffAt_differential {f : S → ℝ} {U : Set S} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x₀ : S} (hx₀ : x₀ ∈ U) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x (mvfderiv I f x)) x₀ := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I hU hf hx₀
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv g
  refine (α.contMDiff x₀).congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually_nhds] with y hy
  have h : mvfderiv I f y = α y := by
    rw [hα, mvfderiv_congr_of_eventuallyEq hy]
  rw [h]

/-- The derivatives of the smooth functions on the manifold separate the tangent vectors. -/
theorem CovFromHessian.eq_of_mvfderiv_eq {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) {u v : TangentSpace I x}
    (h : ∀ f : C^∞⟮I, S; ℝ⟯, mvfderiv I f x u = mvfderiv I f x v) : u = v := by
  rw [CoordinateFrame.expand z hx u, CoordinateFrame.expand z hx v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I z.toOpenPartialHomeomorph.open_source
    (contMDiffOn_coord z k) hx
  rw [← mvfderiv_congr_of_eventuallyEq hg, h g]

/-- The covariant derivative of a differentiable field at a point is the same in all local
coordinates around the point. -/
theorem CovFromHessian.chartCov_eq (D : HessianConnection I S) {n n' : ℕ} {z : LocalCoordinates I S n} {z' : LocalCoordinates I S n'}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} {Γ' : Fin n' → Fin n' → Fin n' → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ)
    (hΓ' : z'.IsChristoffelSymbol D.hessian Γ') {V : ∀ y : S, TangentSpace I y} {x : S} (hx : x ∈ z.source) (hx' : x ∈ z'.source)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x) :
    CovFromHessian.chartCov z Γ V x = CovFromHessian.chartCov z' Γ' V x := by
  ext1 u
  refine CovFromHessian.eq_of_mvfderiv_eq z hx fun f ↦ ?_
  rw [CovFromHessian.mvfderiv_chartCov D hΓ hx hV, CovFromHessian.mvfderiv_chartCov D hΓ' hx' hV]

/-- The covariant derivative of a smooth field in local coordinates is smooth on their domain. -/
theorem CovFromHessian.contMDiffAt_chartCov {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ}
    (hΓ : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Γ k i j) z.source) {V : ∀ y : S, TangentSpace I y}
    (hV : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I S))) {x₀ : S} (hx₀ : x₀ ∈ z.source) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (CovFromHessian.chartCov z Γ V x)) x₀ := by
  have ho : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
  have hc : ∀ k, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y k) z.source := fun k ↦ contMDiffOn_coord z k
  have hd : ∀ k, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ mvfderiv I (fun w ↦ z w k) y (V y)) z.source := fun k y hy ↦
    (CovFromHessian.contMDiffAt_apply
      ((contMDiffOn_coord z k).contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hy)) (hV y)).contMDiffWithinAt
  refine ContMDiffAt.sum_section fun k _ ↦ contMDiffAt_smulRight ?_ (frame_contMDiffAt z hx₀ k)
  refine ContMDiffAt.add_section (contMDiffAt_differential ho (hd k) hx₀) ?_
  refine ContMDiffAt.sum_section fun i _ ↦ ContMDiffAt.sum_section fun j _ ↦ ?_
  exact ContMDiffAt.smul_section (((hΓ k i j).mul (hd j)).contMDiffAt (ho.mem_nhds hx₀)) (contMDiffAt_differential ho (hc i) hx₀)

variable [BoundarylessManifold I S]

/-- Every Hessian connection has a covariant derivative that agrees with the coordinate formula from
its Christoffel symbols. The agreement holds in every chart equipped with those symbols, at each
point of the chart domain where the vector field is differentiable. -/
theorem CovFromHessian.exists_eq_chartCov (D : HessianConnection I S) :
    ∃ cov : CovariantDerivative I E (TangentSpace I : S → Type _),
      ∀ (n : ℕ) (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ), z.IsChristoffelSymbol D.hessian Γ →
        ∀ (V : ∀ y : S, TangentSpace I y) (x : S), x ∈ z.source →
          MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x → cov V x = CovFromHessian.chartCov z Γ V x := by
  choose z hz using fun x : S ↦ (Kallenberg.exists_localCoordinates_mem_source (I := I) x).1
  choose Γ hΓ using fun x : S ↦ HessianConnection.exists_isChristoffelSymbol D (z x)
  have hf : ∀ (f : C^∞⟮I, S; ℝ⟯) (x : S), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x := fun f x ↦ f.contMDiff.contMDiffAt
  refine ⟨⟨fun V x ↦ CovFromHessian.chartCov (z x) (Γ x) V x, ⟨?_, ?_⟩⟩, fun n z' Γ' hΓ' V x hx hV ↦
    CovFromHessian.chartCov_eq D (hΓ x) hΓ' (hz x) hx hV⟩
  · intro V W x hV hW _
    have hVW := mdifferentiableAt_add_section hV hW
    ext1 u
    refine CovFromHessian.eq_of_mvfderiv_eq (z x) (hz x) fun f ↦ ?_
    have h1 : (fun y ↦ mvfderiv I f y ((V + W) y)) = (fun y ↦ mvfderiv I f y (V y)) + fun y ↦ mvfderiv I f y (W y) :=
      funext fun y ↦ map_add _ _ _
    rw [add_apply, map_add, CovFromHessian.mvfderiv_chartCov D (hΓ x) (hz x) hVW, CovFromHessian.mvfderiv_chartCov D (hΓ x) (hz x) hV,
      CovFromHessian.mvfderiv_chartCov D (hΓ x) (hz x) hW, h1, mvfderiv_add (CovFromHessian.mdifferentiableAt_apply (hf f x) hV)
        (CovFromHessian.mdifferentiableAt_apply (hf f x) hW), Pi.add_apply, map_add, add_apply]
    ring
  · intro V g x hV hg _
    have hgV := MDifferentiableAt.smul_section hg hV
    ext1 u
    refine CovFromHessian.eq_of_mvfderiv_eq (z x) (hz x) fun f ↦ ?_
    have h1 : (fun y ↦ mvfderiv I f y ((g • V) y)) = g * fun y ↦ mvfderiv I f y (V y) :=
      funext fun y ↦ map_smul _ _ _
    rw [add_apply, map_add, smul_apply, map_smul, ContinuousLinearMap.smulRight_apply, map_smul,
      CovFromHessian.mvfderiv_chartCov D (hΓ x) (hz x) hgV, CovFromHessian.mvfderiv_chartCov D (hΓ x) (hz x) hV, h1,
      mvfderiv_mul hg (CovFromHessian.mdifferentiableAt_apply (hf f x) hV), Pi.smul_apply', map_smul, add_apply, smul_apply, smul_apply]
    simp only [smul_eq_mul]
    ring

end Connection

section Target

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- Check of `HessianConnection.IsAssociated`, converse: every connection of the book is associated
with a smooth covariant derivative of Mathlib without torsion. -/
theorem HessianConnection_exists_isAssociated [T2Space S] (D : HessianConnection I S) :
    ∃ cov : CovariantDerivative I E (TangentSpace I : S → Type _),
      D.IsAssociated cov ∧ cov.torsion = 0 ∧ CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := by
  obtain ⟨cov, hcov⟩ := CovFromHessian.exists_eq_chartCov D
  refine ⟨cov, fun f V x u ↦ ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (Kallenberg.exists_localCoordinates_mem_source (I := I) x).1
    obtain ⟨Γ, hΓ⟩ := HessianConnection.exists_isChristoffelSymbol D z
    have hV : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) x := (V.contMDiff x).mdifferentiableAt (by simp)
    rw [hcov _ z Γ hΓ V x hz hV, CovFromHessian.mvfderiv_chartCov D hΓ hz hV]
    ring
  · funext x
    obtain ⟨z, hz⟩ := (Kallenberg.exists_localCoordinates_mem_source (I := I) x).1
    obtain ⟨Γ, hΓ⟩ := HessianConnection.exists_isChristoffelSymbol D z
    have hd : ∀ i, MDifferentiableAt I I.tangent (fun y ↦ Bundle.TotalSpace.mk' E (E := TangentSpace I) y (z.coordVector i y)) x :=
      fun i ↦ (frame_contMDiffAt z hz i).mdifferentiableAt (by simp)
    have h0 : ∀ i j, cov.torsion x (z.coordVector i x) (z.coordVector j x) = 0 := by
      intro i j
      rw [cov.torsion_apply (hd i) (hd j), hcov _ z Γ hΓ _ x hz (hd i), hcov _ z Γ hΓ _ x hz (hd j),
        CovFromHessian.chartCov_coordVector z Γ hz, CovFromHessian.chartCov_coordVector z Γ hz,
        mlieBracket_coordVector z hz, sub_zero, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hΓ.symm k i j x hz]
    ext1 u
    ext1 v
    change cov.torsion x u v = 0
    rw [CoordinateFrame.expand z hz u, CoordinateFrame.expand z hz v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, h0, smul_zero, Finset.sum_const_zero]
  · rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
    refine ⟨fun {V} hV ↦ ?_⟩
    have hV' : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, V y⟩ : TangentBundle I S)) := by
      rw [contMDiffOn_univ] at hV
      exact hV.of_le (by simp)
    rw [contMDiffOn_univ]
    intro x
    obtain ⟨z, hz⟩ := (Kallenberg.exists_localCoordinates_mem_source (I := I) x).1
    obtain ⟨Γ, hΓ⟩ := HessianConnection.exists_isChristoffelSymbol D z
    refine (CovFromHessian.contMDiffAt_chartCov hΓ.contMDiffOn hV' hz).congr_of_eventuallyEq ?_
    filter_upwards [z.toOpenPartialHomeomorph.open_source.mem_nhds hz] with y hy
    exact congrArg (Bundle.TotalSpace.mk' (E →L[ℝ] E) (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x) y)
      (hcov _ z Γ hΓ V y hy ((hV' y).mdifferentiableAt (by simp)))

end Target

end Kallenberg.Internal.StochasticGeometry
